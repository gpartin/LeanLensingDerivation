//! Stages 14t, 14u and 14v. Fixed-cutoff Taylor expressions, modulo s^2.
//! Output denominator 2^100, internal 2^160 with --cfg tail. Compile with overflow checks.
use std::collections::HashMap;
use std::io::{self, Read};
use std::ops::{Add, Div, Mul, Neg, Sub};
#[cfg(tail)]
mod wide;
#[cfg(tail)]
use wide::{down, Wide as Num, NIL, Q, RAW};
#[cfg(not(tail))]
type Num = i128;
#[cfg(not(tail))]
const NIL: Num = 0;
#[cfg(not(tail))]
const RAW: Num = 1;
#[cfg(not(tail))]
const Q: i128 = 1 << 100;
#[derive(Copy, Clone, Default, Debug)]
struct I(Num, Num);
const O: I = I(NIL, NIL);
const ONE: I = I(Q, Q);
fn fixed(n: i128) -> I {
    I(Q * n, Q * n)
}
// Floor(ab/2^100) via Euclidean base 2^50 limbs. All intermediate
// products are checked by rustc -C overflow-checks=yes.
#[cfg(not(tail))]
fn down(a: i128, b: i128) -> i128 {
    let mask = (1 << 50) - 1;
    let (x, r, y, s) = (a >> 50, a & mask, b >> 50, b & mask);
    x * y + ((x * s + y * r + ((r * s) >> 50)) >> 50)
}
impl Add for I {
    type Output = Self;
    fn add(self, b: Self) -> Self {
        I(self.0 + b.0, self.1 + b.1)
    }
}
impl Sub for I {
    type Output = Self;
    fn sub(self, b: Self) -> Self {
        I(self.0 - b.1, self.1 - b.0)
    }
}
impl Neg for I {
    type Output = Self;
    fn neg(self) -> Self {
        I(-self.1, -self.0)
    }
}
impl Mul<i128> for I {
    type Output = Self;
    fn mul(self, b: i128) -> Self {
        if b >= 0 {
            I(self.0 * b, self.1 * b)
        } else {
            I(self.1 * b, self.0 * b)
        }
    }
}
impl Div<i128> for I {
    type Output = Self;
    fn div(self, b: i128) -> Self {
        assert!(b > 0);
        I(self.0.div_euclid(b), -(-self.1).div_euclid(b))
    }
}
impl Mul for I {
    type Output = Self;
    fn mul(self, b: Self) -> Self {
        let (a, c, d, e) = (self.0, self.1, b.0, b.1);
        if (a == NIL && c == NIL) || (d == NIL && e == NIL) {
            return O;
        }
        let (lo, hi) = if a >= NIL {
            (
                down(if d < NIL { c } else { a }, d),
                down(if e < NIL { a } else { c }, e),
            )
        } else if c <= NIL {
            (
                down(if e < NIL { c } else { a }, e),
                down(if d < NIL { a } else { c }, d),
            )
        } else if d >= NIL {
            (down(a, e), down(c, e))
        } else if e <= NIL {
            (down(c, d), down(a, d))
        } else {
            (down(a, e).min(down(c, d)), down(a, d).max(down(c, e)))
        };
        I(lo, hi + RAW)
    }
}
macro_rules! pair {
    ($t:ident,$x:ty) => {
        #[derive(Clone, Copy, Default, Debug)]
        struct $t($x, $x);
        impl Add for $t {
            type Output = Self;
            fn add(self, b: Self) -> Self {
                Self(self.0 + b.0, self.1 + b.1)
            }
        }
        impl Sub for $t {
            type Output = Self;
            fn sub(self, b: Self) -> Self {
                Self(self.0 - b.0, self.1 - b.1)
            }
        }
        impl Neg for $t {
            type Output = Self;
            fn neg(self) -> Self {
                Self(-self.0, -self.1)
            }
        }
        impl Mul<i128> for $t {
            type Output = Self;
            fn mul(self, b: i128) -> Self {
                Self(self.0 * b, self.1 * b)
            }
        }
        impl Div<i128> for $t {
            type Output = Self;
            fn div(self, b: i128) -> Self {
                Self(self.0 / b, self.1 / b)
            }
        }
    };
}
pair!(C, I);
pair!(J, C);
pair!(R, I);
impl Mul for C {
    type Output = Self;
    fn mul(self, b: Self) -> Self {
        C(self.0 * b.0 - self.1 * b.1, self.0 * b.1 + self.1 * b.0)
    }
}
impl C {
    fn dot(self, b: Self) -> I {
        self.0 * b.0 + self.1 * b.1
    }
    fn scale(self, b: I) -> C {
        C(self.0 * b, self.1 * b)
    }
}
impl Mul for J {
    type Output = Self;
    fn mul(self, b: Self) -> Self {
        J(self.0 * b.0, self.1 * b.0 + self.0 * b.1)
    }
}
impl Mul for R {
    type Output = Self;
    fn mul(self, b: Self) -> Self {
        R(self.0 * b.0, self.1 * b.0 + self.0 * b.1)
    }
}
impl J {
    fn conj(self) -> J {
        J(C(self.0 .0, -self.0 .1), C(self.1 .0, -self.1 .1))
    }
    fn dot(self, b: J) -> R {
        R(self.0.dot(b.0), self.1.dot(b.0) + self.0.dot(b.1))
    }
    fn scale(self, r: R) -> J {
        J(self.0.scale(r.0), self.1.scale(r.0) + self.0.scale(r.1))
    }
}
impl R {
    // Right derivative of max(f,0). At a possible tie retain the full hull.
    fn plus(self) -> R {
        if self.0 .0 > NIL {
            return self;
        }
        if self.0 .1 < NIL {
            return R(O, O);
        }
        R(I(NIL, self.0 .1), I(self.1 .0.min(NIL), self.1 .1.max(NIL)))
    }
}
const Z: C = C(O, O);
const ZERO: J = J(Z, Z);
#[derive(Clone, Copy)]
struct Site {
    a: J,
    c: J,
    p: J,
    b: J,
    w: J,
}
fn site(a: J, c: J, p: J, b: J) -> Site {
    Site {
        a,
        c,
        p,
        b,
        w: a * b - c * p,
    }
}
type P = [i32; 3];
fn plus(i: P, j: P) -> P {
    [i[0] + j[0], i[1] + j[1], i[2] + j[2]]
}
fn depth(i: P) -> i32 {
    i[1] + i[2]
}
fn lateral(i: P) -> i32 {
    i[1] - i[2]
}
fn norm(i: P) -> i32 {
    i[0].abs() + i[1].abs() + i[2].abs()
}
fn within(i: P, n: i32) -> bool {
    i.iter().all(|k| k.abs() <= n) && norm(i) <= 2 * n
}
struct Start {
    bias: I,
    delay: C,
    rear: C,
    g: [J; 4],
    delta: [J; 4],
    kernel: HashMap<P, I>,
}
impl Start {
    fn load() -> Start {
        let mut input = String::new();
        io::stdin().read_to_string(&mut input).unwrap();
        let mut it = input.split_whitespace();
        let mut value = || {
            let r = I(
                it.next().unwrap().parse().unwrap(),
                it.next().unwrap().parse().unwrap(),
            );
            assert!(r.0 <= r.1);
            r
        };
        let bias = value();
        let mut complex = || C(value(), value());
        let (delay, rear) = (complex(), complex());
        let mut row = || std::array::from_fn(|_| J(complex(), complex()));
        let (g, delta) = (row(), row());
        let mut kernel = HashMap::new();
        while let Some(k) = it.next() {
            let key = [
                k.parse::<i32>().unwrap(),
                it.next().unwrap().parse::<i32>().unwrap(),
                it.next().unwrap().parse::<i32>().unwrap(),
            ];
            let v = I(
                it.next().unwrap().parse().unwrap(),
                it.next().unwrap().parse().unwrap(),
            );
            assert!(v.0 <= v.1);
            kernel.insert(key, v);
        }
        Start {
            bias,
            delay,
            rear,
            g,
            delta,
            kernel,
        }
    }
    fn input(&self, i: P, mid: bool, lit: bool, m: i32) -> Site {
        if depth(i) <= 0 {
            if lit && (i == [0, 0, 0] || i == [0, -1, -1]) {
                let u = if i[1] == 0 { C(ONE, O) } else { self.rear };
                return site(
                    J(if mid { self.delay * u } else { u }, Z),
                    J(C(self.bias, O), Z),
                    ZERO,
                    ZERO,
                );
            }
            return site(ZERO, J(C(fixed(19), O), Z), ZERO, ZERO);
        }
        let mut key = plus(i, [0, 1 - m, -1 - m]).map(i32::abs);
        key.sort_unstable();
        let x = self.kernel[&key];
        let f = |k: usize| {
            let j = self.g[k];
            J(
                j.0,
                j.1.scale(x) + if key == [0, 0, 0] { self.delta[k].1 } else { Z },
            )
        };
        let k = if mid { 2 } else { 0 };
        site(ZERO, f(k), ZERO, f(k + 1))
    }
}
// Reflection of coordinate 0 is an exact symmetry including the point source.
const LIMIT: usize = if cfg!(tail) { 102 } else { 56 };
const W: usize = LIMIT * 2 + 1;
fn idx(i: P) -> usize {
    assert!(i.iter().all(|x| x.abs() <= LIMIT as i32));
    (i[0].unsigned_abs() as usize * W + (i[1] + LIMIT as i32) as usize) * W
        + (i[2] + LIMIT as i32) as usize
}
struct Layer {
    index: Vec<u32>,
    values: Vec<Vec<Site>>,
}
impl Layer {
    fn get(&self, i: P) -> Site {
        self.values[i[0].unsigned_abs() as usize % 8][self.index[idx(i)] as usize]
    }
    fn create(n: i32, lo: i32, hi: i32, f: impl Fn(P) -> Site + Sync) -> Layer {
        let mut l = Layer {
            index: vec![u32::MAX; (LIMIT + 1) * W * W],
            values: Vec::new(),
        };
        let chunks = std::thread::scope(|sc| {
            let mut tasks = Vec::new();
            let fun = &f;
            for id in 0..8 {
                tasks.push(sc.spawn(move || {
                    let mut rows = Vec::new();
                    let mut indices = Vec::new();
                    for x in (id..=n).step_by(8) {
                        for y in -n..=n {
                            for z in (-n).max(lo - y)..=n.min(hi - y) {
                                let p = [x, y, z];
                                if norm(p) > 2 * n {
                                    continue;
                                }
                                indices.push(idx(p));
                                rows.push(fun(p));
                            }
                        }
                    }
                    (indices, rows)
                }));
            }
            tasks
                .into_iter()
                .map(|t| t.join().unwrap())
                .collect::<Vec<_>>()
        });
        for (indices, rows) in chunks {
            for (k, i) in indices.into_iter().enumerate() {
                l.index[i] = k as u32
            }
            l.values.push(rows);
        }
        l
    }
}
fn term(old: &Layer, mid: &Layer, i: P, dirs: &[(P, i128)]) -> Site {
    let u = old.get(i);
    let v = mid.get(i);
    let (mut a, mut c, mut w) = (v.a * 24, v.c * 24, v.w * 24);
    for &(d, h) in dirs {
        let j = mid.get(plus(i, d));
        a = a - j.a * h;
        c = c - j.c * h;
        w = w - j.w * h;
    }
    let rho = v.a.dot(v.a) + v.c.dot(v.c);
    let eta = v.p.dot(v.p) + v.b.dot(v.b);
    let y = rho - R(fixed(361), O);
    let t = (y / 361) * (y / 361);
    let r = eta + y * t * t * 3;
    let k = rho + eta;
    let w = w * 2 / 361;
    site(
        v.a * 2 - u.a - (v.a.scale(r) + v.b.conj() * w + a * 2) / 361,
        v.c * 2 - u.c - (v.c.scale(r) - v.p.conj() * w + c * 2) / 361,
        v.p * 2 - u.p - (v.p.scale(k) - v.c.conj() * w) / 361,
        v.b * 2 - u.b - (v.b.scale(k) + v.a.conj() * w) / 361,
    )
}

// Current.lean, summed over the two active components. Component 1 vanishes.
fn feed(old: Site, v: Site, next: Site, y: Site) -> (R, R) {
    let w = y.w / 361;
    let f0 = (y.a + v.b.conj() * w).dot(next.a - old.a) - (v.c.conj() * w).dot(next.p - old.p);
    let f2 = (y.c - v.p.conj() * w).dot(next.c - old.c) + (v.a.conj() * w).dot(next.b - old.b);
    (f0, f0 + f2)
}
const PLANES: [i32; 7] = [2, 3, 4, 5, 6, 7, 8];
#[derive(Default, Copy, Clone)]
struct Table {
    net: R,
    moment: R,
    plus: R,
    pm: R,
    ret: R,
    rm: R,
}
fn printrow(n: i32, t: i32, z: Table) {
    print!("{} {}", n, t);
    for r in [z.net, z.moment, z.plus, z.pm, z.ret, z.rm] {
        #[cfg(tail)]
        print!(
            " {} {} {} {}",
            r.0 .0.emit(),
            -(-r.0 .1).emit(),
            r.1 .0.emit(),
            -(-r.1 .1).emit()
        );
        #[cfg(not(tail))]
        print!(" {} {} {} {}", r.0 .0, r.0 .1, r.1 .0, r.1 .1);
    }
    println!();
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let n: i32 = args[1].parse().unwrap();
    let m: i32 = args[2].parse().unwrap();
    if cfg!(tail) {
        assert!(m == 1 && (1..=50).contains(&n))
    } else {
        assert!((1..=26).contains(&n) && (0..=3).contains(&m))
    }
    assert!(!cfg!(carrier) || cfg!(tail));
    let input = Start::load();
    let source = input.kernel[&[0, 0, 0]] * 24
        - input.kernel[&[0, 0, 1]] * 12
        - input.kernel[&[0, 1, 1]] * 12;
    assert!(source.0 <= Q * 6 && Q * 6 <= source.1);
    let mut dirs = Vec::new();
    for x in -1..=1 {
        for y in -1..=1 {
            for z in -1..=1 {
                let d = [x, y, z];
                if (1..=2).contains(&norm(d)) {
                    dirs.push((d, (3 - norm(d)) as i128))
                }
            }
        }
    }
    let mut records = vec![[Table::default(); 7]; (n + 1) as usize];
    for lit in [false, true] {
        if cfg!(carrier) && !lit {
            continue;
        }
        let sign = if lit { 1 } else { -1 };
        let lo = if cfg!(tail) { 2 } else { (2 * m).min(1) };
        let hi = if cfg!(carrier) {
            2 * n + 4
        } else if cfg!(tail) {
            7
        } else {
            9 + 2 * m
        };
        // Every midpoint used on the cut lies between lo and hi. Enlarge
        // the dependency set by one C19 shell per polynomial substitution.
        let layer = |r: i32, f: &(dyn Fn(P) -> Site + Sync)| {
            Layer::create(n + 2 + r, lo - 2 * r, hi + 2 * r, f)
        };
        let mut old = layer(n, &|i| input.input(i, false, lit, m));
        let mut mid = layer(n, &|i| input.input(i, true, lit, m));
        let mut total = [Table::default(); 7];
        let mut supplied = [R(O, O); 7];
        let mut local = R(O, O);
        for tick in 1..=n {
            if cfg!(tail) {
                eprintln!("{lit} {tick}");
            }
            let next = layer(n - tick, &|i| {
                // Outside the two launch cones only axial fields remain. The wedge is zero.
                if !cfg!(tail) || lit && (within(i, tick) || within(plus(i, [0, 1, 1]), tick)) {
                    return term(&old, &mid, i, &dirs);
                }
                let u = old.get(i);
                let v = mid.get(i);
                let mut c = v.c * 24;
                for &(d, h) in &dirs {
                    c = c - mid.get(plus(i, d)).c * h
                }
                let rho = v.c.dot(v.c);
                let eta = v.b.dot(v.b);
                let y = rho - R(fixed(361), O);
                let t = (y / 361) * (y / 361);
                let r = eta + y * t * t * 3;
                site(
                    ZERO,
                    v.c * 2 - u.c - (v.c.scale(r) + c * 2) / 361,
                    ZERO,
                    v.b * 2 - u.b - v.b.scale(rho + eta) / 361,
                )
            });
            let link = |i: P, j: P, h: i128| {
                let a = mid.get(i);
                let b = mid.get(j);
                if cfg!(carrier) {
                    // Only the transverse chi coordinate. The blank vanishes identically.
                    let (u, w) = (old.get(i).a, next.get(i).a);
                    let (p, r) = (old.get(j).a, next.get(j).a);
                    let raw = (b.a.dot(w - u) - a.a.dot(r - p)) * h / 2;
                    let edge = (r.dot(r) - p.dot(p) - w.dot(w) + u.dot(u)) * h / 4;
                    let square = |v: J| v.dot(v);
                    let alt =
                        (square(r - a.a) - square(w - b.a) - square(p - a.a) + square(u - b.a)) * h
                            / 4;
                    let corrected = raw + edge;
                    for (x, y) in [(corrected.0, alt.0), (corrected.1, alt.1)] {
                        assert!(x.0 <= y.1 && y.0 <= x.1);
                    }
                    return (raw, corrected);
                }
                let f = feed(old.get(i), a, next.get(i), b);
                let g = feed(old.get(j), b, next.get(j), a);
                ((f.0 - g.0) * h / 2, (f.1 - g.1) * h / 2)
            };
            if m == 0 && lit {
                for &(a, _) in &dirs {
                    if depth(a) != 1 {
                        continue;
                    }
                    let i = plus([0, 1, 1], a);
                    for &(d, h) in &dirs {
                        local = local - link(i, plus(i, d), h).0 * (lateral(d) as i128);
                    }
                }
                printrow(
                    tick,
                    0,
                    Table {
                        net: local,
                        ..Table::default()
                    },
                );
            }
            for (idx, &plane) in PLANES.iter().enumerate() {
                if cfg!(tail) && plane != 2 && plane != 4 {
                    continue;
                }
                let t = plane + 2 * m;
                let z = &mut total[idx];
                for depth_i in t..=t + 1 {
                    for x in 0..=tick + 1 {
                        for y in -tick - 2..=tick + 1 {
                            let i = [x, y, depth_i - y];
                            if !(within(i, tick + 1) || within(plus(i, [0, 1, 1]), tick + 1)) {
                                continue;
                            }
                            for &(d, h) in &dirs {
                                let j = plus(i, d);
                                if depth(j) >= t {
                                    continue;
                                }
                                let v = link(i, j, h).1;
                                let f = if x == 0 { sign } else { 2 * sign };
                                let arm = (lateral(i) + lateral(j)) as i128;
                                let pos = v.plus();
                                let back = (-v).plus();
                                z.net = z.net + v * f;
                                z.moment = z.moment + v * (f * arm) / 2;
                                z.plus = z.plus + pos * f;
                                z.pm = z.pm + pos * (f * arm) / 2;
                                z.ret = z.ret + back * f;
                                z.rm = z.rm + back * (f * arm) / 2;
                            }
                        }
                    }
                }
                let rec = &mut records[tick as usize][idx];
                rec.net = rec.net + z.net;
                rec.moment = rec.moment + z.moment;
                rec.plus = rec.plus + z.plus;
                rec.pm = rec.pm + z.pm;
                rec.ret = rec.ret + z.ret;
                rec.rm = rec.rm + z.rm;
                if lit {
                    printrow(tick, plane, *rec);
                    if cfg!(carrier) {
                        // Independently measure the signed forcing work at each site.
                        let mut work = R(O, O);
                        for x in 0..=tick {
                            for y in -tick..=tick {
                                for z in (t - y).max(-tick)..=tick {
                                    let i = [x, y, z];
                                    if !within(i, tick) && !within(plus(i, [0, 1, 1]), tick) {
                                        continue;
                                    }
                                    let v = mid.get(i);
                                    let mut lap = v.w * 24;
                                    for &(d, h) in &dirs {
                                        lap = lap - mid.get(plus(i, d)).w * h;
                                    }
                                    let y = v.a.dot(v.a) + v.c.dot(v.c) - R(fixed(361), O);
                                    let u = (y / 361) * (y / 361);
                                    let strength = v.p.dot(v.p) + v.b.dot(v.b) + y * u * u * 3;
                                    let force = -v.a.scale(strength) - v.b.conj() * (lap * 2 / 361);
                                    work = work
                                        + force.dot(next.get(i).a - old.get(i).a)
                                            * (if x == 0 { 1 } else { 2 })
                                            / 2;
                                }
                            }
                        }
                        supplied[idx] = supplied[idx] + work;
                    }
                    if cfg!(carrier) && [18, 26, 31, 34, 35, 42, 49, 50].contains(&tick) {
                        // All downstream carrier energy, including one extra shell
                        // for the link terms. Initial energy there is zero.
                        let sq = |v: J| v.dot(v);
                        let mut energy = Table::default();
                        let radius = tick + 1;
                        for x in 0..=radius {
                            for y in -radius..=radius {
                                for z in (t - y).max(-radius)..=radius {
                                    let i = [x, y, z];
                                    if !within(i, radius) && !within(plus(i, [0, 1, 1]), radius) {
                                        continue;
                                    }
                                    let (u, v) = (mid.get(i).a, next.get(i).a);
                                    let mut en = sq(v - u) * 337 / 2;
                                    for &(d, h) in &dirs {
                                        let j = plus(i, d);
                                        en = en
                                            + (sq(mid.get(j).a - v) + sq(next.get(j).a - u)) * h
                                                / 4;
                                    }
                                    let f = if x == 0 { 1 } else { 2 };
                                    energy.net = energy.net + en * f;
                                    energy.moment = energy.moment + en * (f * lateral(i) as i128);
                                }
                            }
                        }
                        energy.plus = supplied[idx];
                        printrow(tick, -plane, energy)
                    }
                }
            }
            old = mid;
            mid = next;
        }
    }
}
