//! Signed fixed point with 160 fractional bits. Compile with overflow checks.
//! hi is signed, lo is the Euclidean remainder modulo 2^64.
use std::ops::{Add, Mul, Neg, Sub};
use std::str::FromStr;
#[derive(Copy, Clone, Default, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Wide(i128, u64);
pub const RAW: Wide = Wide(0, 1);
pub const NIL: Wide = Wide(0, 0);
pub const Q: Wide = Wide(1 << 96, 0);
impl Add for Wide {
    type Output = Self;
    fn add(self, y: Self) -> Self {
        let (r, c) = self.1.overflowing_add(y.1);
        Wide(self.0 + y.0 + c as i128, r)
    }
}
impl Sub for Wide {
    type Output = Self;
    fn sub(self, y: Self) -> Self {
        let (r, c) = self.1.overflowing_sub(y.1);
        Wide(self.0 - y.0 - c as i128, r)
    }
}
impl Neg for Wide {
    type Output = Self;
    fn neg(self) -> Self {
        NIL - self
    }
}
impl Mul<i128> for Wide {
    type Output = Self;
    fn mul(self, b: i128) -> Self {
        let r = self.1 as i128 * b;
        Wide(self.0 * b + (r >> 64), r as u64)
    }
}
impl Wide {
    pub fn div_euclid(self, b: i128) -> Self {
        assert!(0 < b && b <= u64::MAX as i128);
        let (q, r) = (self.0.div_euclid(b), self.0.rem_euclid(b));
        Wide(q, (((r as u128) << 64 | self.1 as u128) / b as u128) as u64)
    }
    fn limbs(self) -> [u64; 3] {
        let x = if self < NIL { -self } else { self };
        [x.1, x.0 as u64, (x.0 >> 64) as u64]
    }
    // Round down to the 100-bit output grid.
    pub fn emit(self) -> i128 {
        (self.0 * 16) + ((self.1 >> 60) as i128)
    }
}
impl FromStr for Wide {
    type Err = ();
    fn from_str(s: &str) -> Result<Self, ()> {
        let digits = s.strip_prefix('-').unwrap_or(s);
        if digits.is_empty() {
            return Err(());
        }
        let mut v = NIL;
        for c in digits.bytes() {
            if !c.is_ascii_digit() {
                return Err(());
            }
            v = v * 10 + Wide(0, (c - b'0') as u64);
        }
        Ok(if s.starts_with('-') { -v } else { v })
    }
}
// Each unsigned partial product plus a limb and carry fits in u128.
// Keep product bits 160..351, rounding a negative remainder toward -infinity.
pub fn down(a: Wide, b: Wide) -> Wide {
    let (x, y) = (a.limbs(), b.limbs());
    let mut p = [0u64; 6];
    for i in 0..3 {
        let mut carry = 0;
        for j in 0..3 {
            let z = (x[i] as u128) * (y[j] as u128) + p[i + j] as u128 + carry;
            p[i + j] = z as u64;
            carry = z >> 64;
        }
        p[i + 3] = carry as u64;
    }
    assert!(p[5] < (1 << 31));
    let high = (p[3] as u128 >> 32) | ((p[4] as u128) << 32) | ((p[5] as u128) << 96);
    let q = Wide(high as i128, (p[2] >> 32) | (p[3] << 32));
    if (a < NIL) == (b < NIL) {
        q
    } else if p[0] | p[1] | (p[2] & 0xffff_ffff) == 0 {
        -q
    } else {
        -q - RAW
    }
}
