//! Validated dense permutations with a fixed degree and GAP's right action.
use caylex_core::{Error, Result, validate_degree};

/// A bijection on `0..degree`. Trailing fixed points are retained deliberately:
/// mixed degrees are rejected at API boundaries instead of padded implicitly.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Permutation {
    images: Box<[u32]>,
}

impl Permutation {
    pub fn new(images: Vec<u32>) -> Result<Self> {
        let degree = images.len();
        validate_degree(degree)?;
        let mut seen = vec![false; degree];
        for (point, &image) in images.iter().enumerate() {
            if image as usize >= degree {
                return Err(Error::InvalidImage {
                    point,
                    image,
                    degree,
                });
            }
            if std::mem::replace(&mut seen[image as usize], true) {
                return Err(Error::DuplicateImage(image));
            }
        }
        Ok(Self::from_valid_images(images))
    }

    fn from_valid_images(images: Vec<u32>) -> Self {
        Self {
            images: images.into_boxed_slice(),
        }
    }

    pub fn identity(degree: usize) -> Result<Self> {
        validate_degree(degree)?;
        Ok(Self::from_valid_images((0..degree as u32).collect()))
    }

    /// Construct from disjoint cycles. Empty and singleton cycles are allowed;
    /// repeated points (even between cycles) are rejected.
    pub fn from_cycles(degree: usize, cycles: &[&[u32]]) -> Result<Self> {
        let mut p = Self::identity(degree)?;
        let mut seen = vec![false; degree];
        for cycle in cycles {
            for &point in *cycle {
                if point as usize >= degree {
                    return Err(Error::PointOutOfRange { point, degree });
                }
                if std::mem::replace(&mut seen[point as usize], true) {
                    return Err(Error::DuplicateImage(point));
                }
            }
            for (i, &point) in cycle.iter().enumerate() {
                p.images[point as usize] = cycle[(i + 1) % cycle.len()];
            }
        }
        Ok(p)
    }

    pub fn degree(&self) -> usize {
        self.images.len()
    }
    pub fn images(&self) -> &[u32] {
        &self.images
    }
    pub fn apply(&self, point: u32) -> Result<u32> {
        self.images
            .get(point as usize)
            .copied()
            .ok_or(Error::PointOutOfRange {
                point,
                degree: self.degree(),
            })
    }
    pub fn is_identity(&self) -> bool {
        self.first_moved_point().is_none()
    }
    pub fn first_moved_point(&self) -> Option<u32> {
        self.images
            .iter()
            .enumerate()
            .find(|&(i, &x)| i != x as usize)
            .map(|(i, _)| i as u32)
    }

    /// `self * rhs`: first apply self, then rhs, so `(p*q)[x] = q[p[x]]`.
    pub fn compose(&self, rhs: &Self) -> Result<Self> {
        let mut images = Vec::with_capacity(self.degree());
        self.compose_into(rhs, &mut images)?;
        Ok(Self::from_valid_images(images))
    }

    /// Reuse the caller's allocation. On a degree error, `out` is unchanged.
    pub fn compose_into(&self, rhs: &Self, out: &mut Vec<u32>) -> Result<()> {
        if rhs.degree() != self.degree() {
            return Err(Error::DegreeMismatch {
                expected: self.degree(),
                actual: rhs.degree(),
            });
        }
        out.clear();
        out.extend(self.images.iter().map(|&x| rhs.images[x as usize]));
        Ok(())
    }

    pub fn inverse(&self) -> Self {
        let mut images = vec![0; self.degree()];
        for (point, &image) in self.images.iter().enumerate() {
            images[image as usize] = point as u32;
        }
        Self::from_valid_images(images)
    }

    pub fn pow(&self, exponent: i64) -> Self {
        let mut factor = if exponent < 0 {
            self.inverse()
        } else {
            self.clone()
        };
        let mut power = exponent.unsigned_abs();
        let mut result = Self::identity(self.degree()).expect("validated degree");
        while power != 0 {
            if power & 1 != 0 {
                result = result.compose(&factor).expect("same degree");
            }
            power >>= 1;
            if power != 0 {
                factor = factor.compose(&factor).expect("same degree");
            }
        }
        result
    }
}
