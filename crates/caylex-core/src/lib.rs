//! Shared errors and an exact, unbounded group order.
pub mod resources;
pub use resources::{ResourceContext, ResourceLimits, ResourceScope};
use std::fmt;
pub const ENGINE_VERSION: u32 = 6;

pub type Result<T> = std::result::Result<T, Error>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    DegreeTooLarge(usize),
    DegreeMismatch {
        expected: usize,
        actual: usize,
    },
    InvalidImage {
        point: usize,
        image: u32,
        degree: usize,
    },
    DuplicateImage(u32),
    PointOutOfRange {
        point: u32,
        degree: usize,
    },
    DuplicateBasePoint(u32),
    InvalidGraph(String),
    InvalidConstraint(String),
    SearchLimit {
        nodes: u64,
        limit: u64,
    },
    DepthLimit {
        depth: usize,
        limit: usize,
    },
    TimeLimit {
        elapsed_ms: u64,
        limit_ms: u64,
    },
    MemoryLimit {
        used_bytes: usize,
        limit_bytes: usize,
    },
    Verification(String),
    ResourceControl(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DegreeTooLarge(n) => write!(f, "degree {n} exceeds the u32 point domain"),
            Self::DegreeMismatch { expected, actual } => {
                write!(f, "degree mismatch: expected {expected}, got {actual}")
            }
            Self::InvalidImage {
                point,
                image,
                degree,
            } => write!(f, "image {image} of point {point} is outside 0..{degree}"),
            Self::DuplicateImage(x) => write!(f, "duplicate permutation image {x}"),
            Self::PointOutOfRange { point, degree } => {
                write!(f, "point {point} is outside 0..{degree}")
            }
            Self::DuplicateBasePoint(x) => write!(f, "duplicate base point {x}"),
            Self::InvalidGraph(s) => write!(f, "invalid graph: {s}"),
            Self::InvalidConstraint(s) => write!(f, "invalid constraint: {s}"),
            Self::SearchLimit { nodes, limit } => write!(
                f,
                "search node limit {limit} reached after {nodes} nodes; no complete result"
            ),
            Self::DepthLimit { depth, limit } => write!(
                f,
                "search depth {depth} exceeds limit {limit}; no complete result"
            ),
            Self::TimeLimit {
                elapsed_ms,
                limit_ms,
            } => write!(
                f,
                "search time limit {limit_ms}ms reached after {elapsed_ms}ms; no complete result"
            ),
            Self::MemoryLimit {
                used_bytes,
                limit_bytes,
            } => write!(
                f,
                "search memory limit {limit_bytes} bytes exceeded at {used_bytes} bytes; no complete result"
            ),
            Self::ResourceControl(s) => write!(f, "resource control failed: {s}"),
            Self::Verification(s) => write!(f, "chain verification failed: {s}"),
        }
    }
}
impl std::error::Error for Error {}

pub fn validate_degree(degree: usize) -> Result<()> {
    if degree > u32::MAX as usize {
        return Err(Error::DegreeTooLarge(degree));
    }
    Ok(())
}

/// Nonnegative integer, stored in base 10^9. Group orders never silently overflow.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GroupOrder(Vec<u32>);

impl PartialOrd for GroupOrder {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for GroupOrder {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0
            .len()
            .cmp(&other.0.len())
            .then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
    }
}

impl GroupOrder {
    const BASE: u64 = 1_000_000_000;

    pub fn zero() -> Self {
        Self(vec![0])
    }

    pub fn one() -> Self {
        Self(vec![1])
    }

    pub fn from_u128(value: u128) -> Self {
        if value == 0 {
            return Self::zero();
        }
        let mut out = Self::one();
        out.multiply_u128(value);
        out
    }

    pub fn is_zero(&self) -> bool {
        self.0.len() == 1 && self.0[0] == 0
    }

    pub fn is_one(&self) -> bool {
        self.0.len() == 1 && self.0[0] == 1
    }

    fn normalize(&mut self) {
        while self.0.len() > 1 && self.0.last() == Some(&0) {
            self.0.pop();
        }
        if self.0.is_empty() {
            self.0.push(0);
        }
    }

    pub fn multiply(&mut self, factor: u32) {
        if factor == 0 || self.is_zero() {
            self.0.clear();
            self.0.push(0);
            return;
        }
        let mut carry = 0u64;
        for limb in &mut self.0 {
            let value = u64::from(*limb) * u64::from(factor) + carry;
            *limb = (value % Self::BASE) as u32;
            carry = value / Self::BASE;
        }
        while carry != 0 {
            self.0.push((carry % Self::BASE) as u32);
            carry /= Self::BASE;
        }
        self.normalize();
    }

    pub fn multiply_u128(&mut self, factor: u128) {
        if let Ok(small) = u32::try_from(factor) {
            self.multiply(small);
            return;
        }
        if self.is_zero() {
            return;
        }
        // Multiplying a base-1e9 limb directly by an arbitrary u128 can
        // overflow even though this type's result is unbounded. Split the
        // coefficient into limbs too; each accumulation then fits in u64.
        let mut digits = Vec::new();
        let mut remaining = factor;
        while remaining != 0 {
            digits.push((remaining % 1_000_000_000) as u32);
            remaining /= 1_000_000_000;
        }
        let mut product = vec![0u32; self.0.len() + digits.len()];
        for (i, &left) in self.0.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &right) in digits.iter().enumerate() {
                let value = u64::from(left) * u64::from(right) + u64::from(product[i + j]) + carry;
                product[i + j] = (value % Self::BASE) as u32;
                carry = value / Self::BASE;
            }
            product[i + digits.len()] = carry as u32;
        }
        self.0 = product;
        self.normalize();
    }

    pub fn multiply_order(&mut self, other: &Self) {
        if self.is_zero() || other.is_zero() {
            self.0.clear();
            self.0.push(0);
            return;
        }
        let mut product = vec![0u32; self.0.len() + other.0.len()];
        for (i, &left) in self.0.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &right) in other.0.iter().enumerate() {
                let value = u64::from(left) * u64::from(right) + u64::from(product[i + j]) + carry;
                product[i + j] = (value % Self::BASE) as u32;
                carry = value / Self::BASE;
            }
            product[i + other.0.len()] = carry as u32;
        }
        self.0 = product;
        self.normalize();
    }

    pub fn to_u128(&self) -> Option<u128> {
        self.0.iter().rev().try_fold(0u128, |n, &x| {
            n.checked_mul(1_000_000_000)?.checked_add(u128::from(x))
        })
    }

    pub fn div_rem_u32(&self, rhs: u32) -> Option<(Self, u32)> {
        if rhs == 0 {
            return None;
        }
        let rhs_u64 = u64::from(rhs);
        let mut quot = vec![0u32; self.0.len()];
        let mut rem = 0u64;
        for (i, &limb) in self.0.iter().enumerate().rev() {
            let cur = rem * Self::BASE + u64::from(limb);
            quot[i] = (cur / rhs_u64) as u32;
            rem = cur % rhs_u64;
        }
        let mut q = Self(quot);
        q.normalize();
        Some((q, rem as u32))
    }

    fn sub_assign(&mut self, other: &Self) {
        debug_assert!(*self >= *other);
        let mut borrow = 0i64;
        for (i, limb) in self.0.iter_mut().enumerate() {
            let rhs = other.0.get(i).copied().unwrap_or(0);
            let diff = i64::from(*limb) - i64::from(rhs) - borrow;
            if diff < 0 {
                *limb = (diff + Self::BASE as i64) as u32;
                borrow = 1;
            } else {
                *limb = diff as u32;
                borrow = 0;
            }
        }
        self.normalize();
    }

    pub fn div_rem(&self, rhs: &Self) -> Option<(Self, Self)> {
        if rhs.is_zero() {
            return None;
        }
        if self < rhs {
            return Some((Self::zero(), self.clone()));
        }
        if let (Some(a), Some(b)) = (self.to_u128(), rhs.to_u128()) {
            return Some((Self::from_u128(a / b), Self::from_u128(a % b)));
        }
        if rhs.0.len() == 1 {
            let (q, r) = self.div_rem_u32(rhs.0[0])?;
            return Some((q, Self(vec![r])));
        }
        let mut rem = Self::zero();
        let mut quot = vec![0u32; self.0.len()];
        for (i, &limb) in self.0.iter().enumerate().rev() {
            if rem.is_zero() {
                rem.0[0] = limb;
            } else {
                rem.0.insert(0, limb);
            }
            if &rem < rhs {
                continue;
            }
            let mut lo = 0u32;
            let mut hi = (Self::BASE - 1) as u32;
            while lo < hi {
                let mid = lo + (hi - lo).div_ceil(2);
                let mut prod = rhs.clone();
                prod.multiply(mid);
                if prod <= rem {
                    lo = mid;
                } else {
                    hi = mid - 1;
                }
            }
            quot[i] = lo;
            if lo != 0 {
                let mut prod = rhs.clone();
                prod.multiply(lo);
                rem.sub_assign(&prod);
            }
        }
        let mut q = Self(quot);
        q.normalize();
        Some((q, rem))
    }

    /// Exact division `self / rhs`, returning `None` if `rhs == 0` or `rhs` does
    /// not divide `self` evenly.
    pub fn div_exact(&self, rhs: &Self) -> Option<Self> {
        let (q, r) = self.div_rem(rhs)?;
        r.is_zero().then_some(q)
    }

    pub fn gcd(&self, other: &Self) -> Self {
        let mut a = self.clone();
        let mut b = other.clone();
        while !b.is_zero() {
            if let (Some(x), Some(y)) = (a.to_u128(), b.to_u128()) {
                let mut u = x;
                let mut v = y;
                while v != 0 {
                    let t = u % v;
                    u = v;
                    v = t;
                }
                return Self::from_u128(u);
            }
            let (_, r) = a.div_rem(&b).expect("nonzero divisor");
            a = b;
            b = r;
        }
        a
    }

    pub fn lcm(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let g = self.gcd(other);
        let mut q = self.div_exact(&g).expect("gcd divides self");
        q.multiply_order(other);
        q
    }

    /// Prime factorization of a positive integer into `(prime, multiplicity)`
    /// pairs in ascending prime order. Returns an empty vector for `0` or `1`.
    pub fn factorize(&self) -> Vec<(Self, u32)> {
        if self.is_zero() || self.is_one() {
            return Vec::new();
        }
        let mut rem = self.clone();
        let mut factors = Vec::new();
        let mut count = 0u32;
        while rem.0[0] % 2 == 0 {
            rem = rem.div_rem_u32(2).unwrap().0;
            count += 1;
        }
        if count > 0 {
            factors.push((Self::from_u128(2), count));
        }
        let mut d = 3u32;
        while !rem.is_one() {
            if let Some(n) = rem.to_u128() {
                if u128::from(d) * u128::from(d) > n {
                    break;
                }
            } else if d > 100_000 {
                break;
            }
            if let Some((q, 0)) = rem.div_rem_u32(d) {
                let mut exp = 1u32;
                rem = q;
                while let Some((q2, 0)) = rem.div_rem_u32(d) {
                    rem = q2;
                    exp += 1;
                }
                factors.push((Self::from_u128(u128::from(d)), exp));
            }
            d += 2;
        }
        if !rem.is_one() {
            if let Some(mut n) = rem.to_u128() {
                let mut p = u64::from(d);
                while u128::from(p) * u128::from(p) <= n {
                    if n % u128::from(p) == 0 {
                        let mut exp = 0u32;
                        while n % u128::from(p) == 0 {
                            n /= u128::from(p);
                            exp += 1;
                        }
                        factors.push((Self::from_u128(u128::from(p)), exp));
                    }
                    p += 2;
                }
                if n > 1 {
                    factors.push((Self::from_u128(n), 1));
                }
            } else {
                factors.push((rem, 1));
            }
        }
        factors
    }
}

impl fmt::Display for GroupOrder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut limbs = self.0.iter().rev();
        write!(f, "{}", limbs.next().unwrap())?;
        for limb in limbs {
            write!(f, "{limb:09}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn factorial_beyond_machine_integer() {
        let mut order = GroupOrder::one();
        for n in 2..=40 {
            order.multiply(n);
        }
        assert_eq!(
            order.to_string(),
            "815915283247897734345611269596115894272000000000"
        );
        assert_eq!(order.to_u128(), None);
        order.multiply(0);
        assert_eq!(order.to_string(), "0");
    }
}
