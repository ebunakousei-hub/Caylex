//! Validated dense permutations with a fixed degree and GAP's right action.
use caylex_core::{Error, GroupOrder, Result, validate_degree};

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
        let mut small_seen = [0u64; 4];
        let mut large_seen = Vec::new();
        let seen = if degree <= 256 {
            &mut small_seen[..]
        } else {
            large_seen.resize(degree.div_ceil(64), 0u64);
            &mut large_seen[..]
        };
        for (point, &image) in images.iter().enumerate() {
            if image as usize >= degree {
                return Err(Error::InvalidImage {
                    point,
                    image,
                    degree,
                });
            }
            let word = &mut seen[image as usize / 64];
            let bit = 1u64 << (image % 64);
            if *word & bit != 0 {
                return Err(Error::DuplicateImage(image));
            }
            *word |= bit;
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
        let mut small_seen = [0u64; 4];
        let mut large_seen = Vec::new();
        let seen = if degree <= 256 {
            &mut small_seen[..]
        } else {
            large_seen.resize(degree.div_ceil(64), 0u64);
            &mut large_seen[..]
        };
        for cycle in cycles {
            for &point in *cycle {
                if point as usize >= degree {
                    return Err(Error::PointOutOfRange { point, degree });
                }
                let word = &mut seen[point as usize / 64];
                let bit = 1u64 << (point % 64);
                if *word & bit != 0 {
                    return Err(Error::DuplicateImage(point));
                }
                *word |= bit;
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
        match exponent {
            0 => return Self::identity(self.degree()).expect("validated degree"),
            1 => return self.clone(),
            -1 => return self.inverse(),
            _ => {}
        }
        // The result doubles as the visited set. MAX is outside the validated
        // point domain, even at the largest supported degree.
        let mut images = vec![u32::MAX; self.degree()];
        for start in 0..self.degree() {
            if images[start] != u32::MAX {
                continue;
            }
            let mut len = 1;
            let mut point = self.images[start] as usize;
            while point != start {
                len += 1;
                point = self.images[point] as usize;
            }
            // Cycle lengths fit in i64; rem_euclid also handles i64::MIN.
            let shift = exponent.rem_euclid(len) as usize;
            let mut image = start;
            for _ in 0..shift {
                image = self.images[image] as usize;
            }
            loop {
                images[point] = image as u32;
                point = self.images[point] as usize;
                image = self.images[image] as usize;
                if point == start {
                    break;
                }
            }
        }
        Self::from_valid_images(images)
    }

    /// Conjugate `self` by `by` in right action: `by^-1 * self * by`.
    pub fn conjugate_by(&self, by: &Self) -> Result<Self> {
        if by.degree() != self.degree() {
            return Err(Error::DegreeMismatch {
                expected: self.degree(),
                actual: by.degree(),
            });
        }
        let mut images = vec![0; self.degree()];
        for (x, &bx) in by.images.iter().enumerate() {
            images[bx as usize] = by.images[self.images[x] as usize];
        }
        Ok(Self::from_valid_images(images))
    }

    /// Group-theoretic commutator `[self, other] = self^-1 * other^-1 * self * other`.
    pub fn commutator(&self, other: &Self) -> Result<Self> {
        if other.degree() != self.degree() {
            return Err(Error::DegreeMismatch {
                expected: self.degree(),
                actual: other.degree(),
            });
        }
        let self_inv = self.inverse();
        let other_inv = other.inverse();
        let mut images = Vec::with_capacity(self.degree());
        for x in 0..self.degree() {
            let a = self_inv.images[x] as usize;
            let b = other_inv.images[a] as usize;
            let c = self.images[b] as usize;
            images.push(other.images[c]);
        }
        Ok(Self::from_valid_images(images))
    }

    /// Non-trivial disjoint cycles, each starting with its smallest point and
    /// ordered by their starting points.
    pub fn disjoint_cycles(&self) -> Vec<Vec<u32>> {
        let n = self.degree();
        let mut visited = vec![false; n];
        let mut cycles = Vec::new();
        for start in 0..n {
            if visited[start] {
                continue;
            }
            visited[start] = true;
            let next = self.images[start] as usize;
            if next == start {
                continue;
            }
            let mut cycle = vec![start as u32];
            let mut cur = next;
            while cur != start {
                visited[cur] = true;
                cycle.push(cur as u32);
                cur = self.images[cur] as usize;
            }
            cycles.push(cycle);
        }
        cycles
    }

    /// Sorted `(cycle_length, multiplicity)` pairs for all moved cycles (`length >= 2`).
    pub fn cycle_structure(&self) -> Vec<(usize, usize)> {
        let n = self.degree();
        let mut visited = vec![false; n];
        let mut lengths = Vec::new();
        for start in 0..n {
            if visited[start] {
                continue;
            }
            visited[start] = true;
            let mut cur = self.images[start] as usize;
            if cur == start {
                continue;
            }
            let mut len = 1usize;
            while cur != start {
                visited[cur] = true;
                len += 1;
                cur = self.images[cur] as usize;
            }
            lengths.push(len);
        }
        lengths.sort_unstable();
        let mut out: Vec<(usize, usize)> = Vec::new();
        for len in lengths {
            if let Some(last) = out.last_mut().filter(|(l, _)| *l == len) {
                last.1 += 1;
            } else {
                out.push((len, 1));
            }
        }
        out
    }

    /// Exact multiplicative order of this permutation (LCM of its cycle lengths).
    pub fn order(&self) -> GroupOrder {
        let mut order = GroupOrder::one();
        for (len, _) in self.cycle_structure() {
            order = order.lcm(&GroupOrder::from_u128(len as u128));
        }
        order
    }

    /// Sign (`1` for even, `-1` for odd) of this permutation.
    pub fn sign(&self) -> i8 {
        let n = self.degree();
        let mut visited = vec![false; n];
        let mut transpositions = 0usize;
        for start in 0..n {
            if visited[start] {
                continue;
            }
            visited[start] = true;
            let mut cur = self.images[start] as usize;
            while cur != start {
                visited[cur] = true;
                transpositions += 1;
                cur = self.images[cur] as usize;
            }
        }
        if transpositions % 2 == 0 { 1 } else { -1 }
    }

    pub fn is_even(&self) -> bool {
        self.sign() == 1
    }

    /// Format in canonical 0-based cycle notation, e.g. `(0,1,2)(3,4)` or `()` for identity.
    pub fn to_cycle_string(&self) -> String {
        let cycles = self.disjoint_cycles();
        if cycles.is_empty() {
            return "()".to_string();
        }
        let mut out = String::new();
        for cycle in cycles {
            out.push('(');
            for (i, pt) in cycle.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&pt.to_string());
            }
            out.push(')');
        }
        out
    }

    /// Parse 0-based disjoint cycle notation such as `(0,1,2)(3,4)`, `(0 1 2)`, or `()`.
    pub fn parse_cycles(degree: usize, input: &str) -> Result<Self> {
        validate_degree(degree)?;
        let trimmed = input.trim();
        if trimmed.is_empty() || trimmed == "()" || trimmed.eq_ignore_ascii_case("id") {
            return Self::identity(degree);
        }
        let mut cycles: Vec<Vec<u32>> = Vec::new();
        let mut current: Option<Vec<u32>> = None;
        let mut token = String::new();
        let flush_token = |tok: &mut String, cur: &mut Vec<u32>| -> Result<()> {
            if !tok.is_empty() {
                let pt = tok.parse::<u32>().map_err(|_| {
                    Error::InvalidConstraint(format!("invalid cycle point {:?}", tok))
                })?;
                tok.clear();
                cur.push(pt);
            }
            Ok(())
        };
        for ch in trimmed.chars() {
            match ch {
                '(' => {
                    if current.is_some() || !token.is_empty() {
                        return Err(Error::InvalidConstraint(
                            "unexpected '(' in cycle notation".into(),
                        ));
                    }
                    current = Some(Vec::new());
                }
                ')' => {
                    let Some(mut cur) = current.take() else {
                        return Err(Error::InvalidConstraint(
                            "unexpected ')' in cycle notation".into(),
                        ));
                    };
                    flush_token(&mut token, &mut cur)?;
                    cycles.push(cur);
                }
                ',' | ' ' | '\t' | '\n' | '\r' => {
                    if let Some(cur) = current.as_mut() {
                        flush_token(&mut token, cur)?;
                    } else if ch == ',' {
                        return Err(Error::InvalidConstraint(
                            "unexpected ',' outside cycle".into(),
                        ));
                    }
                }
                c if c.is_ascii_digit() => {
                    if current.is_none() {
                        return Err(Error::InvalidConstraint(
                            "cycle points must be enclosed in parentheses".into(),
                        ));
                    }
                    token.push(c);
                }
                other => {
                    return Err(Error::InvalidConstraint(format!(
                        "unexpected character {other:?} in cycle notation"
                    )));
                }
            }
        }
        if current.is_some() || !token.is_empty() {
            return Err(Error::InvalidConstraint(
                "unclosed '(' in cycle notation".into(),
            ));
        }
        let refs: Vec<&[u32]> = cycles.iter().map(Vec::as_slice).collect();
        Self::from_cycles(degree, &refs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validation_crosses_stack_bitset_boundary() {
        for n in [0, 1, 63, 64, 65, 255, 256, 257, 1024] {
            let images: Vec<_> = (0..n as u32).rev().collect();
            assert!(Permutation::new(images.clone()).is_ok());
            if n > 1 {
                let mut duplicate = images.clone();
                duplicate[n - 1] = duplicate[0];
                assert_eq!(
                    Permutation::new(duplicate),
                    Err(Error::DuplicateImage(images[0]))
                );
            }
            if n > 0 {
                let mut invalid = images;
                invalid[n - 1] = n as u32;
                assert_eq!(
                    Permutation::new(invalid),
                    Err(Error::InvalidImage {
                        point: n - 1,
                        image: n as u32,
                        degree: n,
                    })
                );
            }
        }
    }

    fn repeated_squaring(p: &Permutation, exponent: i64) -> Permutation {
        let mut factor = if exponent < 0 { p.inverse() } else { p.clone() };
        let mut power = exponent.unsigned_abs();
        let mut result = Permutation::identity(p.degree()).unwrap();
        while power != 0 {
            if power & 1 != 0 {
                result = result.compose(&factor).unwrap();
            }
            factor = factor.compose(&factor).unwrap();
            power >>= 1;
        }
        result
    }

    #[test]
    fn cycle_powers_match_independent_squaring_including_signed_extremes() {
        for n in [0, 1, 2, 17, 256, 257, 1024] {
            // Disjoint cycles with different lengths and fixed points.
            let mut images: Vec<u32> = (0..n).collect();
            for chunk in images.chunks_mut(7) {
                chunk.rotate_left(1);
            }
            let p = Permutation::new(images).unwrap();
            for exponent in [i64::MIN, -1025, -7, -1, 0, 1, 2, 7, 1025, i64::MAX] {
                assert_eq!(p.pow(exponent), repeated_squaring(&p, exponent));
            }
        }
    }
}
