package main

import (
	"os"
	"strconv"
	"sync"
	"time"
)

type Tarea struct {
	id   int
	dato []byte
}
type Resultado struct {
	id   int
	suma uint32
	raiz float32
}
type Cola[T any] struct {
	mu    sync.Mutex
	datos []T
}

//go:noinline
func (c *Cola[T]) Meter(x T) { c.mu.Lock(); defer c.mu.Unlock(); c.datos = append(c.datos, x) }

//go:noinline
func (c *Cola[T]) Sacar() (x T, ok bool) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.datos) == 0 {
		return
	}
	x, c.datos = c.datos[0], c.datos[1:]
	return x, true
}

//go:noinline
func suma(b []byte) uint32 {
	h := uint32(2166136261)
	for _, x := range b {
		h = (h ^ uint32(x)) * 16777619
	}
	return h
}

//go:noinline
func mezcla(a int8, b uint16, c float32, d float64, e string, f bool) (float32, uint16, bool) {
	if f {
		return c + float32(d), b + uint16(a), len(e) > 3
	}
	return c * 2, b, false
}

//go:noinline
func muchos(a, b, c, d, e, f, g, h, i, j, k, l int) (int, int) { return a + c + e + g + i + k, b*d - f*h + j*l }

//go:noinline
func contador(n int) func(int) int { return func(x int) int { n += x; return n } }

func obrero(entra <-chan Tarea, sale chan<- Resultado, fin *sync.WaitGroup) {
	defer fin.Done()
	for t := range entra {
		s := suma(t.dato)
		sale <- Resultado{t.id, s, float32(s) / 3}
	}
}

//go:noinline
func espera(c <-chan Resultado, limite time.Duration) (Resultado, bool) {
	select {
	case r, ok := <-c:
		return r, ok
	case <-time.After(limite):
		return Resultado{}, false
	}
}

func main() {
	entra, sale := make(chan Tarea, 4), make(chan Resultado, 8)
	var fin sync.WaitGroup
	for range 3 {
		fin.Add(1)
		go obrero(entra, sale, &fin)
	}
	for i := range 6 {
		entra <- Tarea{i, []byte("tarea " + strconv.Itoa(i))}
	}
	close(entra)
	fin.Wait()
	total := uint32(0)
	for range 6 {
		r, _ := espera(sale, time.Second)
		total ^= r.suma
	}
	c := &Cola[string]{}
	c.Meter("uno")
	x, ok := c.Sacar()
	f, u, b := mezcla(-3, 500, 1.5, 2.25, x+"dos", ok)
	n := contador(10)
	n(5)
	p, q := muchos(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)
	os.Stdout.WriteString(strconv.FormatUint(uint64(total), 16) + " " + x + " " + strconv.FormatFloat(float64(f), 'f', 2, 32) + " " + strconv.Itoa(int(u)) + " " + strconv.FormatBool(b) + " " + strconv.Itoa(n(1)) + " " + strconv.Itoa(p) + " " + strconv.Itoa(q) + "\n")
}
