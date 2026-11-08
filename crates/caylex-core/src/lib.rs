//! Shared errors and an exact, unbounded group order.
use std::fmt;
pub const ENGINE_VERSION: u32 = 5;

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
    Verification(String),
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

/// Nonnegative integer, stored in base 10^9. Only the operations needed for
/// products of orbit sizes are exposed; group orders never silently overflow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroupOrder(Vec<u32>);

impl GroupOrder {
    pub fn one() -> Self {
        Self(vec![1])
    }

    pub fn multiply(&mut self, factor: u32) {
        let mut carry = 0u64;
        for limb in &mut self.0 {
            let value = u64::from(*limb) * u64::from(factor) + carry;
            *limb = (value % 1_000_000_000) as u32;
            carry = value / 1_000_000_000;
        }
        while carry != 0 {
            self.0.push((carry % 1_000_000_000) as u32);
            carry /= 1_000_000_000;
        }
        while self.0.len() > 1 && self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    pub fn multiply_u128(&mut self, factor: u128) {
        if let Ok(small) = u32::try_from(factor) {
            self.multiply(small);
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
                product[i + j] = (value % 1_000_000_000) as u32;
                carry = value / 1_000_000_000;
            }
            product[i + digits.len()] = carry as u32;
        }
        self.0 = product;
        while self.0.len() > 1 && self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    pub fn to_u128(&self) -> Option<u128> {
        self.0.iter().rev().try_fold(0u128, |n, &x| {
            n.checked_mul(1_000_000_000)?.checked_add(u128::from(x))
        })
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
