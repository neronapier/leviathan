import java.io.*;
import java.net.URI;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;
import java.util.stream.*;
import javax.tools.*;

/** Compila por separado cada .java de una carpeta contra las clases originales y resume los fallos. */
public class Recompila {
    static final class Nada extends SimpleJavaFileObject {
        Nada(String n) { super(URI.create("mem:///" + n.replace('.', '/').replace('$', '_') + ".class"), Kind.CLASS); }
        @Override public OutputStream openOutputStream() { return OutputStream.nullOutputStream(); }
    }
    /** Fuente en memoria con el módulo que le corresponde. */
    static final class Fuente extends SimpleJavaFileObject {
        final String texto;
        Fuente(Path p) throws IOException { super(p.toUri(), Kind.SOURCE); texto = Files.readString(p); }
        @Override public CharSequence getCharContent(boolean b) { return texto; }
    }

    public static void main(String[] a) throws Exception {
        Path raiz = Path.of(a[0]);
        String modulo = a[1].startsWith("mod:") ? a[1].substring(4) : null;
        int hilos = Integer.parseInt(a[2]);
        Path informe = Path.of(a[3]);
        List<Path> fs;
        try (var s = Files.walk(raiz)) {
            fs = s.filter(p -> p.toString().endsWith(".java") && !p.endsWith("module-info.java") && !p.endsWith("package-info.java")).sorted().collect(Collectors.toList());
        }
        JavaCompiler jc = ToolProvider.getSystemJavaCompiler();
        AtomicInteger bien = new AtomicInteger();
        Map<Path, String> malos = new ConcurrentSkipListMap<>();
        ExecutorService ex = Executors.newFixedThreadPool(hilos);
        for (Path p : fs) ex.submit(() -> {
            Path tmp = null;
            try {
                var d = new DiagnosticCollector<JavaFileObject>();
                var ops = new ArrayList<>(List.of("-proc:none", "-implicit:none", "-nowarn", "-Xmaxerrs", "3", "-XDrawDiagnostics", "--enable-preview", "--release", "25"));
                if (modulo != null) {
                    ops.subList(ops.size() - 3, ops.size()).clear();
                    tmp = Files.createTempDirectory("rec");
                    Path q = tmp.resolve(raiz.relativize(p));
                    Files.createDirectories(q.getParent());
                    Files.copy(p, q);
                    ops.addAll(List.of("--patch-module", modulo + "=" + tmp));
                } else ops.addAll(List.of("-cp", a[1]));
                var base = jc.getStandardFileManager(d, null, null);
                var fm = new ForwardingJavaFileManager<StandardJavaFileManager>(base) {
                    @Override public JavaFileObject getJavaFileForOutput(Location l, String c, JavaFileObject.Kind k, FileObject s) { return new Nada(c); }
                };
                var u = base.getJavaFileObjects(tmp == null ? p : tmp.resolve(raiz.relativize(p)));
                boolean ok = jc.getTask(Writer.nullWriter(), fm, d, ops, null, u).call();
                if (ok) bien.incrementAndGet();
                else malos.put(p, d.getDiagnostics().stream().filter(x -> x.getKind() == Diagnostic.Kind.ERROR).limit(3).map(x -> x.getLineNumber() + ": " + x.getMessage(Locale.ENGLISH).replace('\n', ' ') + " [" + x.getCode() + "]").collect(Collectors.joining("\n    ")));
                fm.close();
            } catch (Throwable t) {
                malos.put(p, "0: " + t);
            } finally {
                if (tmp != null) try (var s = Files.walk(tmp)) { s.sorted(Comparator.reverseOrder()).forEach(x -> x.toFile().delete()); } catch (IOException e) { }
            }
        });
        ex.shutdown();
        ex.awaitTermination(1, TimeUnit.HOURS);
        try (var w = Files.newBufferedWriter(informe)) { for (var e : malos.entrySet()) w.write(e.getKey() + "\n    " + e.getValue() + "\n"); }
        System.out.printf("%d de %d archivos vuelven a compilar (%.1f %%)%n", bien.get(), fs.size(), 100.0 * bien.get() / Math.max(1, fs.size()));
        malos.values().stream().map(s -> s.replaceFirst("^.*?\\[(compiler[^\\n]*)\\](?s:.*)$", "$1")).collect(Collectors.groupingBy(s -> s.length() > 90 ? s.substring(0, 90) : s, Collectors.counting())).entrySet().stream().sorted(Map.Entry.<String, Long>comparingByValue().reversed()).limit(12).forEach(e -> System.out.println("  " + e.getValue() + "  " + e.getKey()));
    }
}
