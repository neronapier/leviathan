const vm = require("vm"), fs = require("fs"), util = require("util");
globalThis.print = (...a) => process.stdout.write(a.map((x) => typeof x === "string" ? x : typeof x === "object" && x !== null ? util.inspect(x) : typeof x === "function" ? "fn" : Object.is(x, -0) ? "-0" : String(x)).join(" ") + "\n");
process.on("uncaughtException", (e) => { if (e && e.code === "ERR_SCRIPT_EXECUTION_TIMEOUT") process.exit(3); process.stdout.write("EXC " + (e && e.name) + "\n"); process.exit(0); });
process.on("unhandledRejection", (e) => { process.stdout.write("REJ " + (e && e.name) + "\n"); process.exit(0); });
new vm.Script(fs.readFileSync(process.argv[2], "utf8"), { filename: "programa.js", importModuleDynamically: vm.constants && vm.constants.USE_MAIN_CONTEXT_DEFAULT_LOADER }).runInThisContext({ timeout: 8000 });
setTimeout(() => { process.stdout.write("AGOTADO\n"); process.exit(3); }, 9000).unref();
