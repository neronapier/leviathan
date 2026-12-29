package main

import (
	"errors"
	"fmt"
	"os"
	"sort"
	"strings"
)

type Articulo struct {
	Nombre string
	Precio float64
	Cantidad int
	Marcas []string
}
type Valorado interface {
	Valor() float64
	Describir() (string, int)
}
type Lote struct {
	Articulos []Articulo
	Indice    map[string]int
}

var ErrVacio = errors.New("lote vacío")

//go:noinline
func (a *Articulo) Valor() float64 { return a.Precio * float64(a.Cantidad) }

//go:noinline
func (a *Articulo) Describir() (string, int) { return a.Nombre + "/" + strings.Join(a.Marcas, ","), len(a.Marcas) }

//go:noinline
func (l *Lote) Valor() float64 {
	t := 0.0
	for i := range l.Articulos {
		t += l.Articulos[i].Valor()
	}
	return t
}

//go:noinline
func (l *Lote) Describir() (string, int) { return fmt.Sprintf("lote de %d", len(l.Articulos)), len(l.Indice) }

//go:noinline
func (l *Lote) Anadir(a Articulo) {
	if l.Indice == nil {
		l.Indice = map[string]int{}
	}
	l.Indice[a.Nombre] = len(l.Articulos)
	l.Articulos = append(l.Articulos, a)
}

//go:noinline
func (l *Lote) Buscar(n string) (Articulo, bool) {
	i, ok := l.Indice[n]
	if !ok {
		return Articulo{}, false
	}
	return l.Articulos[i], true
}

//go:noinline
func extremos(l []Articulo) (menor, mayor float64, donde int, err error) {
	if len(l) == 0 {
		return 0, 0, -1, ErrVacio
	}
	menor, mayor = l[0].Precio, l[0].Precio
	for i, a := range l {
		if a.Precio < menor {
			menor = a.Precio
		}
		if a.Precio > mayor {
			mayor, donde = a.Precio, i
		}
	}
	return
}

//go:noinline
func dividir(a, b int) (c, r int, err error) {
	defer func() {
		if x := recover(); x != nil {
			err = fmt.Errorf("recuperado: %v", x)
		}
	}()
	return a / b, a % b, nil
}

//go:noinline
func mostrar(v Valorado) {
	s, n := v.Describir()
	fmt.Printf("%s %d %.2f\n", s, n, v.Valor())
}

func main() {
	l := &Lote{}
	for i, n := range []string{"tornillo", "tuerca", "arandela"} {
		l.Anadir(Articulo{n, 1.5 * float64(i+1), 10 - i, []string{"acero", n[:3]}})
	}
	mostrar(l)
	mostrar(&l.Articulos[1])
	fmt.Println(extremos(l.Articulos))
	fmt.Println(extremos(nil))
	fmt.Println(dividir(17, 5))
	fmt.Println(dividir(1, len(os.Args)-1))
	a, ok := l.Buscar("tuerca")
	fmt.Println(a.Nombre, ok)
	sort.Slice(l.Articulos, func(i, j int) bool { return l.Articulos[i].Nombre < l.Articulos[j].Nombre })
	fmt.Println(l.Articulos[0].Nombre)
}
