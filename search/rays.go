package main

import (
	"bufio"
	"flag"
	"fmt"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

const n = 30
const scale = 100_000_000.0

type point struct{ x, y int64 }
type configuration [n]point
type counts [n * n]int

func determinant(a, b, c point) int64 {
	return (b.x-a.x)*(c.y-a.y) - (b.y-a.y)*(c.x-a.x)
}

func edge(a, b int) (int, int) {
	if a < b {
		return a*n + b, 1
	}
	return b*n + a, -1
}

func accumulate(c configuration) (counts, int, bool) {
	var sides counts
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			for k := j + 1; k < n; k++ {
				det := determinant(c[i], c[j], c[k])
				if det == 0 {
					return sides, 0, false
				}
				if det > 0 {
					sides[i*n+j]++
					sides[j*n+k]++
				} else {
					sides[i*n+k]++
				}
			}
		}
	}
	h := 0
	for _, left := range sides {
		if left == 14 {
			h++
		}
	}
	return sides, h, true
}

type event struct {
	time  float64
	edges [3]int
	delta [3]int
}

type byTime []event

func (x byTime) Len() int           { return len(x) }
func (x byTime) Less(i, j int) bool { return x[i].time < x[j].time }
func (x byTime) Swap(i, j int)      { x[i], x[j] = x[j], x[i] }

type weights [n]int

func quality(sides counts, weights weights) int {
	score := 0
	for _, left := range sides {
		score += weights[left]
	}
	return score
}

func sweep(c configuration, sides counts, moving int, dx, dy, limit float64, w weights, r *rand.Rand, force bool, buffer []event) (float64, int, int) {
	start := c[moving]
	for i := 0; i < n; i++ {
		if i == moving {
			continue
		}
		ei, si := edge(moving, i)
		for j := i + 1; j < n; j++ {
			if j == moving {
				continue
			}
			det := float64(determinant(c[i], c[j], start))
			rate := float64(c[j].x-c[i].x)*dy - float64(c[j].y-c[i].y)*dx
			if (det > 0) == (rate > 0) || rate == 0 {
				continue
			}
			t := -det / rate
			if t >= limit {
				continue
			}
			delta := 1
			if det > 0 {
				delta = -1
			}
			ej, sj := edge(moving, j)
			buffer = append(buffer, event{t, [3]int{i*n + j, ei, ej}, [3]int{delta, delta * si, -delta * sj}})
		}
	}
	sort.Sort(byTime(buffer))
	score := quality(sides, w)
	bestScore := math.MinInt
	bestTime := 0.0
	ties := 0
	h := 0
	for _, left := range sides {
		if left == 14 {
			h++
		}
	}
	choose := func(left, right float64) {
		if right-left < 0.3 {
			return
		}
		if h >= 70 {
			// Give a witness priority over a higher secondary score.
			score += 10000
			defer func() { score -= 10000 }()
		}
		if score > bestScore {
			bestScore, ties = score, 0
		}
		if score == bestScore {
			ties++
			if r.Intn(ties) == 0 {
				bestTime = left + (0.2+0.6*r.Float64())*(right-left)
			}
		}
	}
	if !force {
		end := limit
		if len(buffer) > 0 {
			end = buffer[0].time
		}
		choose(0, end)
	}
	for a, e := range buffer {
		for k, key := range e.edges {
			v := sides[key]
			score -= w[v]
			if v == 14 {
				h--
			}
			v += e.delta[k]
			if v < 0 || v >= n {
				panic("invalid incremental orientation count")
			}
			sides[key] = v
			if v == 14 {
				h++
			}
			score += w[v]
		}
		end := limit
		if a+1 < len(buffer) {
			end = buffer[a+1].time
		}
		choose(e.time, end)
	}
	return bestTime, bestScore, len(buffer)
}

func load(path string) (configuration, error) {
	var c configuration
	f, err := os.Open(path)
	if err != nil {
		return c, err
	}
	defer f.Close()
	r := bufio.NewReader(f)
	var pts [n][2]float64
	for i := range pts {
		if _, err = fmt.Fscan(r, &pts[i][0], &pts[i][1]); err != nil {
			return c, err
		}
	}
	var low, high [2]float64
	low, high = pts[0], pts[0]
	for _, p := range pts {
		for j := 0; j < 2; j++ {
			low[j] = math.Min(low[j], p[j])
			high[j] = math.Max(high[j], p[j])
		}
	}
	span := math.Max(high[0]-low[0], high[1]-low[1])
	for i, p := range pts {
		c[i] = point{int64(math.Round((p[0] - (high[0]+low[0])/2) * scale / span)), int64(math.Round((p[1] - (high[1]+low[1])/2) * scale / span))}
	}
	return c, nil
}

func write(path string, c configuration) error {
	var contents strings.Builder
	for _, p := range c {
		fmt.Fprintf(&contents, "%d %d\n", p.x, p.y)
	}
	return os.WriteFile(path, []byte(contents.String()), 0644)
}

func recenter(c configuration) configuration {
	minX, maxX, minY, maxY := c[0].x, c[0].x, c[0].y, c[0].y
	for _, p := range c {
		minX = min(minX, p.x)
		maxX = max(maxX, p.x)
		minY = min(minY, p.y)
		maxY = max(maxY, p.y)
	}
	span := max(maxX-minX, maxY-minY)
	if span < 2*int64(scale) {
		return c
	}
	for i, p := range c {
		c[i] = point{(2*p.x - minX - maxX) * int64(scale) / (2 * span), (2*p.y - minY - maxY) * int64(scale) / (2 * span)}
	}
	return c
}

type tally struct{ rays, events, accepted, at69 atomic.Uint64 }

func main() {
	workers := flag.Int("threads", 8, "number of workers")
	firstWorker := flag.Int("first-worker", 0, "index of the first worker, for replay")
	seconds := flag.Int("seconds", 240, "seconds to search, or zero for no time limit")
	maxRays := flag.Int("max-rays", 0, "ray limit per worker, or zero for no ray limit")
	seedPaths := flag.String("seeds", "seed30.txt", "comma-separated coordinate files")
	runSeed := flag.Int64("rng", 527603001, "starting random seed")
	out := flag.String("out", ".", "directory for candidate coordinates")
	flag.Parse()
	if *workers < 1 || *firstWorker < 0 || *seconds < 0 || *maxRays < 0 || (*seconds == 0 && *maxRays == 0) {
		panic("specify a positive worker count and at least one search limit")
	}
	var seeds []configuration
	for _, path := range strings.Split(*seedPaths, ",") {
		c, err := load(path)
		if err != nil {
			panic(err)
		}
		_, h, ok := accumulate(c)
		if !ok {
			panic("collinear seed")
		}
		fmt.Printf("seed %s: %d halving lines\n", path, h)
		seeds = append(seeds, c)
	}
	var totals tally
	var found atomic.Bool
	var best atomic.Int32
	var group sync.WaitGroup
	start := time.Now()
	stop := start.Add(time.Duration(*seconds) * time.Second)
	for id := *firstWorker; id < *firstWorker+*workers; id++ {
		group.Add(1)
		go func() {
			defer group.Done()
			r := rand.New(rand.NewSource(*runSeed + int64(id)*1009))
			buffer := make([]event, 0, (n-1)*(n-2)/2)
			c := seeds[id%len(seeds)]
			sides, h, _ := accumulate(c)
			elite, eliteH := c, h
			var w weights
			setWeights := func() {
				w = weights{}
				w[14] = [4]int{32, 20, 55, 24}[id%4]
				w[13] = [4]int{0, 2, 3, 1}[id%4]
				w[15] = w[13]
				w[12] = [4]int{0, 0, 1, 1}[id%4]
				w[16] = w[12]
			}
			setWeights()
			for iteration := 0; ; iteration++ {
				if *maxRays > 0 && iteration >= *maxRays {
					return
				}
				if iteration%128 == 0 && ((*seconds > 0 && time.Now().After(stop)) || found.Load()) {
					return
				}
				phase := iteration % 3072
				if phase == 0 && iteration != 0 {
					if r.Intn(3) == 0 {
						c = seeds[r.Intn(len(seeds))]
					} else {
						c = elite
					}
					sides, h, _ = accumulate(c)
				}
				angle := 2 * math.Pi * r.Float64()
				dy, dx := math.Sincos(angle)
				moving := r.Intn(n)
				limit := scale * math.Pow(10, -3.5+3.8*r.Float64())
				if id%4 == 0 {
					limit *= 0.35
				}
				force := r.Intn(100) < 12 || phase < 8
				travel, predicted, events := sweep(c, sides, moving, dx, dy, limit, w, r, force, buffer)
				totals.rays.Add(1)
				totals.events.Add(uint64(events))
				if travel == 0 {
					continue
				}
				trial := c
				trial[moving].x += int64(math.Round(travel * dx))
				trial[moving].y += int64(math.Round(travel * dy))
				trial = recenter(trial)
				next, nextH, ok := accumulate(trial)
				if !ok {
					continue
				}
				nextScore := quality(next, w)
				if nextH < 70 && predicted >= 10000 {
					continue
				}
				if nextH >= 70 {
					path := filepath.Join(*out, fmt.Sprintf("counterexample-worker-%d.txt", id))
					if err := write(path, trial); err != nil {
						panic(err)
					}
					fmt.Printf("HIT %d halving lines at %s, worker=%d iteration=%d\n", nextH, path, id, iteration)
					best.Store(int32(nextH))
					found.Store(true)
					return
				}
				gap := nextScore - quality(sides, w)
				temperature := float64(w[14]) * (0.18 + 0.8*math.Pow(1-float64(phase)/3072, 3))
				if gap >= 0 || force && (phase < 8 || r.Float64() < math.Exp(float64(gap)/temperature)) {
					c, sides, h = trial, next, nextH
					totals.accepted.Add(1)
					if h >= 69 {
						seen := totals.at69.Add(1)
						if seen%8192 == 1 {
							path := filepath.Join(*out, fmt.Sprintf("elite-%d-%d.txt", id, seen))
							if err := write(path, c); err != nil {
								panic(err)
							}
						}
					}
					if h > eliteH || h == eliteH && r.Intn(64) == 0 {
						elite, eliteH = c, h
					}
					for previous := best.Load(); int32(h) > previous; previous = best.Load() {
						if best.CompareAndSwap(previous, int32(h)) {
							break
						}
					}
				}
			}
		}()
	}
	finished := make(chan struct{})
	go func() { group.Wait(); close(finished) }()
	log := func() {
		fmt.Printf("elapsed=%s rays=%d boundaries=%d accepted=%d accepted-at-69=%d best=%d found=%t\n", time.Since(start).Round(time.Second), totals.rays.Load(), totals.events.Load(), totals.accepted.Load(), totals.at69.Load(), best.Load(), found.Load())
	}
	ticker := time.NewTicker(20 * time.Second)
	defer ticker.Stop()
	for {
		select {
		case <-ticker.C:
			log()
		case <-finished:
			log()
			return
		}
	}
}
