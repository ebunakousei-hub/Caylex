//! Shared errors and an exact, unbounded group order.
pub mod resources;
pub use resources::{ResourceContext, ResourceLimits, ResourceScope};
use std::fmt;
/// Major version of the engine (the `caylex` crates share it). 7 (7.0.0): Hopcroft refinement and new canonical code versions.
pub const ENGINE_VERSION: u32 = 7;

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

    pub fn from_u128(mut value: u128) -> Self {
        let mut limbs = Vec::with_capacity(5);
        loop {
            limbs.push((value % u128::from(Self::BASE)) as u32);
            value /= u128::from(Self::BASE);
            if value == 0 {
                return Self(limbs);
            }
        }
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
        // A base-1e9 limb times an arbitrary u128 can overflow; split the
        // factor into limbs too, so each accumulation fits in u64.
        match u32::try_from(factor) {
            Ok(small) => self.multiply(small),
            Err(_) => self.multiply_order(&Self::from_u128(factor)),
        }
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

    /// `self += other`.
    pub fn add_order(&mut self, other: &Self) {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        let mut carry = 0u64;
        for (i, limb) in self.0.iter_mut().enumerate() {
            let value = u64::from(*limb) + u64::from(other.0.get(i).copied().unwrap_or(0)) + carry;
            *limb = (value % Self::BASE) as u32;
            carry = value / Self::BASE;
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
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
    /// Exact trial division; large prime factors can take impractical time.
    /// Use `try_factorize` to honor an active cooperative resource scope.
    /// Panics if a prime multiplicity exceeds the return type's u32 capacity.
    pub fn factorize(&self) -> Vec<(Self, u32)> {
        self.factorize_with_checkpoint(&mut || Ok(()))
            .expect("prime multiplicity exceeds u32")
    }

    /// Exact trial division with cooperative resource-limit checks.
    pub fn try_factorize(&self) -> Result<Vec<(Self, u32)>> {
        self.factorize_with_checkpoint(&mut resources::checkpoint)
    }

    fn factorize_with_checkpoint(
        &self,
        check: &mut impl FnMut() -> Result<()>,
    ) -> Result<Vec<(Self, u32)>> {
        check()?;
        if self.is_zero() || self.is_one() {
            return Ok(Vec::new());
        }
        let mut rem = self.clone();
        let mut factors = Vec::new();
        let mut count = 0u32;
        while rem.0[0] % 2 == 0 {
            rem = rem.div_rem_u32(2).unwrap().0;
            count = Self::next_multiplicity(count)?;
            if count % 256 == 0 {
                check()?;
            }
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
            }
            if d % 512 == 1 {
                check()?;
            }
            if let Some((q, 0)) = rem.div_rem_u32(d) {
                let mut exp = 1u32;
                rem = q;
                while let Some((q2, 0)) = rem.div_rem_u32(d) {
                    rem = q2;
                    exp = Self::next_multiplicity(exp)?;
                    if exp % 256 == 0 {
                        check()?;
                    }
                }
                factors.push((Self::from_u128(u128::from(d)), exp));
            }
            if let Some(next) = d.checked_add(2) {
                d = next;
            } else {
                // No bounded divisor type is sufficient for arbitrary orders.
                // Every odd divisor through u32::MAX was tested exactly.
                Self::factorize_tail(rem, Self::from_u128(u128::from(d) + 2), &mut factors, check)?;
                check()?;
                return Ok(factors);
            }
        }
        if !rem.is_one() {
            // Only the proven bound d*d > rem exits the trial loop here.
            factors.push((rem, 1));
        }
        check()?;
        Ok(factors)
    }

    fn factorize_tail(
        mut rem: Self,
        mut divisor: Self,
        factors: &mut Vec<(Self, u32)>,
        check: &mut impl FnMut() -> Result<()>,
    ) -> Result<()> {
        let mut trials = 0usize;
        while !rem.is_one() {
            if trials % 256 == 0 {
                check()?;
            }
            trials = trials.wrapping_add(1);
            let mut square = divisor.clone();
            square.multiply_order(&divisor);
            if square > rem {
                factors.push((rem, 1));
                break;
            }
            let mut exponent = 0u32;
            while let Some((quotient, remainder)) = rem.div_rem(&divisor) {
                if !remainder.is_zero() {
                    break;
                }
                rem = quotient;
                exponent = Self::next_multiplicity(exponent)?;
                if exponent % 256 == 0 {
                    check()?;
                }
            }
            if exponent != 0 {
                factors.push((divisor.clone(), exponent));
            }
            let mut carry = 2u64;
            for limb in &mut divisor.0 {
                let sum = u64::from(*limb) + carry;
                *limb = (sum % Self::BASE) as u32;
                carry = sum / Self::BASE;
                if carry == 0 {
                    break;
                }
            }
            if carry != 0 {
                divisor.0.push(carry as u32);
            }
        }
        Ok(())
    }

    fn next_multiplicity(exponent: u32) -> Result<u32> {
        exponent
            .checked_add(1)
            .ok_or_else(|| Error::InvalidConstraint("prime multiplicity exceeds u32".into()))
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
    fn addition_carries_across_limbs_and_matches_u128() {
        for (a, b) in [
            (0u128, 0u128),
            (999_999_999, 1),
            (u128::MAX / 3, u128::MAX / 3),
            (7, 1 << 100),
        ] {
            let mut x = GroupOrder::from_u128(a);
            x.add_order(&GroupOrder::from_u128(b));
            assert_eq!(x.to_u128(), Some(a + b));
        }
        let mut big = GroupOrder::from_u128(u128::MAX);
        big.multiply(10);
        let mut sum = big.clone();
        sum.add_order(&big);
        big.multiply(2);
        assert_eq!(sum, big);
    }
    #[test]
    fn division_gcd_and_lcm_match_coprime_identities_beyond_u128() {
        let mut a = GroupOrder::from_u128(u128::MAX);
        a.multiply_u128(u128::MAX);
        let mut b = GroupOrder::from_u128(u128::MAX - 2);
        b.multiply_u128(u128::MAX - 2);
        let mut expected_lcm = a.clone();
        expected_lcm.multiply_order(&b);
        expected_lcm.multiply(42);
        a.multiply(42);
        b.multiply(42);
        let (quotient, remainder) = a.div_rem(&b).unwrap();
        let mut expected_remainder = GroupOrder::from_u128(u128::MAX - 1);
        expected_remainder.multiply(168);
        assert_eq!(quotient, GroupOrder::one());
        assert_eq!(remainder, expected_remainder);
        assert_eq!(a.gcd(&b), GroupOrder::from_u128(42));
        assert_eq!(a.lcm(&b), expected_lcm);
        assert!(a.div_exact(&b).is_none());
    }
    #[test]
    fn trial_factorization_handles_divisors_above_u32_without_truncation() {
        for (prime, start, bound) in [
            (1_000_000_007u128, 999_999_999u128, 31_623),
            (4_294_967_311, 4_294_967_311, 65_537),
        ] {
            assert!((2..=bound).all(|d| prime % d != 0));
            let p = GroupOrder::from_u128(prime);
            let mut n = GroupOrder::one();
            for _ in 0..5 {
                n.multiply_order(&p);
            }
            assert!(n.to_u128().is_none());
            let mut factors = Vec::new();
            GroupOrder::factorize_tail(n, GroupOrder::from_u128(start), &mut factors, &mut || {
                Ok(())
            })
            .unwrap();
            assert_eq!(factors, vec![(p, 5)]);
        }
    }

    #[test]
    fn interrupted_factorization_returns_an_error_and_preserves_the_input() {
        let n = GroupOrder::from_u128(100_003u128.pow(4));
        let mut calls = 0;
        let answer = n.factorize_with_checkpoint(&mut || {
            calls += 1;
            if calls > 1 {
                Err(Error::TimeLimit {
                    elapsed_ms: 2,
                    limit_ms: 1,
                })
            } else {
                Ok(())
            }
        });
        assert!(matches!(answer, Err(Error::TimeLimit { .. })));
        assert_eq!(n.factorize(), vec![(GroupOrder::from_u128(100_003), 4)]);
        assert!(GroupOrder::next_multiplicity(u32::MAX).is_err());
    }

    #[test]
    fn factorization_matches_independent_small_integer_trial_division() {
        for n in 0..=2048u128 {
            let mut rem = n;
            let mut expected = vec![];
            for d in 2..=n {
                let mut exp = 0;
                while rem > 1 && rem % d == 0 {
                    rem /= d;
                    exp += 1;
                }
                if exp != 0 {
                    expected.push((GroupOrder::from_u128(d), exp));
                }
                if rem <= 1 {
                    break;
                }
            }
            assert_eq!(GroupOrder::from_u128(n).try_factorize().unwrap(), expected);
        }
    }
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
