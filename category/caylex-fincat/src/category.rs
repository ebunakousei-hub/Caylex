//! Finite categories given by their composition tables, checked on
//! construction.
//!
//! Composition is written in diagrammatic order: `f ; g` is `f` followed by
//! `g` (it is `g ∘ f`), defined exactly when `cod f = dom g`, as for paths
//! in `caylex-cset`.
use crate::error::{Error, Result};

/// The raw tables of a finite category with `objects` objects and
/// `m = dom.len()` morphisms: `dom[f]`, `cod[f]`, `identity[c]`, and
/// `compose[f * m + g] = Some(f ; g)` when `cod f = dom g` (`None`
/// otherwise).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct FinCatData {
    pub objects: usize,
    pub dom: Vec<u32>,
    pub cod: Vec<u32>,
    pub identity: Vec<u32>,
    pub compose: Vec<Option<u32>>,
}

/// A finite category whose tables satisfy the axioms: endpoints, identity
/// laws and associativity. It can only be obtained from
/// [`ValidatedFinCat::new`] (or the constructions built on it).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ValidatedFinCat {
    data: FinCatData,
    /// The morphisms leaving each object, in increasing order.
    leaving: Vec<Vec<u32>>,
}

impl ValidatedFinCat {
    /// Checks, in order: table lengths; ranges; that `identity[c]` is an
    /// endomorphism of `c`; that `f ; g` is defined exactly for composable
    /// pairs and goes from `dom f` to `cod g`; both identity laws; and
    /// associativity on every composable triple. The last check costs the
    /// number of composable triples (at most `m³`).
    pub fn new(data: FinCatData) -> Result<Self> {
        let m = data.dom.len();
        let length = |what, expected: usize, actual: usize| {
            if expected == actual {
                Ok(())
            } else {
                Err(Error::WrongLength {
                    what,
                    expected,
                    actual,
                })
            }
        };
        length("cod", m, data.cod.len())?;
        length("identity", data.objects, data.identity.len())?;
        length(
            "compose",
            m.checked_mul(m).ok_or(Error::TooLarge(m))?,
            data.compose.len(),
        )?;
        let range = |what, values: &[u32], bound: usize| match values
            .iter()
            .position(|&v| v as usize >= bound)
        {
            Some(index) => Err(Error::OutOfRange {
                what,
                index,
                value: values[index],
            }),
            None => Ok(()),
        };
        range("dom", &data.dom, data.objects)?;
        range("cod", &data.cod, data.objects)?;
        range("identity", &data.identity, m)?;
        if let Some(index) = data
            .compose
            .iter()
            .position(|v| v.is_some_and(|h| h as usize >= m))
        {
            return Err(Error::OutOfRange {
                what: "compose",
                index,
                value: data.compose[index].unwrap(),
            });
        }
        for (c, &id) in data.identity.iter().enumerate() {
            if data.dom[id as usize] != c as u32 || data.cod[id as usize] != c as u32 {
                return Err(Error::NotAnIdentity { object: c as u32 });
            }
        }
        let mut leaving = vec![Vec::new(); data.objects];
        for f in 0..m {
            leaving[data.dom[f] as usize].push(f as u32);
        }
        let category = Self { data, leaving };
        let d = &category.data;
        for f in 0..m as u32 {
            for g in 0..m as u32 {
                let composable = d.cod[f as usize] == d.dom[g as usize];
                match category.then(f, g) {
                    Some(h) if composable => {
                        if d.dom[h as usize] != d.dom[f as usize]
                            || d.cod[h as usize] != d.cod[g as usize]
                        {
                            return Err(Error::CompositeEndpoints {
                                first: f,
                                second: g,
                            });
                        }
                    }
                    None if !composable => {}
                    _ => {
                        return Err(Error::CompositionDomain {
                            first: f,
                            second: g,
                        });
                    }
                }
            }
        }
        for f in 0..m as u32 {
            let (a, b) = (d.dom[f as usize], d.cod[f as usize]);
            if category.then(d.identity[a as usize], f) != Some(f)
                || category.then(f, d.identity[b as usize]) != Some(f)
            {
                return Err(Error::IdentityLaw { morphism: f });
            }
        }
        for f in 0..m as u32 {
            for &g in &category.leaving[d.cod[f as usize] as usize] {
                let fg = category.then(f, g).unwrap();
                for &h in &category.leaving[d.cod[g as usize] as usize] {
                    let gh = category.then(g, h).unwrap();
                    if category.then(fg, h) != category.then(f, gh) {
                        return Err(Error::Associativity {
                            first: f,
                            second: g,
                            third: h,
                        });
                    }
                }
            }
        }
        Ok(category)
    }

    /// The category of a preorder on `0..n`: one morphism `a -> b` for each
    /// pair with `leq(a, b)`, composed by transitivity. Fails unless `leq`
    /// is reflexive and transitive.
    pub fn preorder(n: usize, leq: impl Fn(u32, u32) -> bool) -> Result<Self> {
        let mut index = vec![None; n * n];
        let (mut dom, mut cod) = (Vec::new(), Vec::new());
        for a in 0..n as u32 {
            for b in 0..n as u32 {
                if leq(a, b) {
                    index[a as usize * n + b as usize] = Some(dom.len() as u32);
                    dom.push(a);
                    cod.push(b);
                }
            }
        }
        let m = dom.len();
        let identity = (0..n)
            .map(|a| index[a * n + a].ok_or(Error::NotAnIdentity { object: a as u32 }))
            .collect::<Result<_>>()?;
        let mut compose = vec![None; m * m];
        for f in 0..m {
            for g in 0..m {
                if cod[f] == dom[g] {
                    compose[f * m + g] = index[dom[f] as usize * n + cod[g] as usize];
                }
            }
        }
        Self::new(FinCatData {
            objects: n,
            dom,
            cod,
            identity,
            compose,
        })
    }

    /// The one-object category of the monoid on `0..table.len()` with
    /// product `table[a][b]` (read as `a ; b`) and unit `unit`. Fails unless
    /// the table is associative with that unit. A group gives `BG`.
    pub fn monoid(table: &[Vec<u32>], unit: u32) -> Result<Self> {
        let m = table.len();
        let mut compose = Vec::with_capacity(m * m);
        for row in table {
            if row.len() != m {
                return Err(Error::WrongLength {
                    what: "monoid table row",
                    expected: m,
                    actual: row.len(),
                });
            }
            compose.extend(row.iter().map(|&h| Some(h)));
        }
        Self::new(FinCatData {
            objects: 1,
            dom: vec![0; m],
            cod: vec![0; m],
            identity: vec![unit],
            compose,
        })
    }

    pub fn data(&self) -> &FinCatData {
        &self.data
    }
    pub fn object_count(&self) -> usize {
        self.data.objects
    }
    pub fn morphism_count(&self) -> usize {
        self.data.dom.len()
    }
    pub fn dom(&self, f: u32) -> u32 {
        self.data.dom[f as usize]
    }
    pub fn cod(&self, f: u32) -> u32 {
        self.data.cod[f as usize]
    }
    pub fn identity(&self, object: u32) -> u32 {
        self.data.identity[object as usize]
    }
    pub fn is_identity(&self, f: u32) -> bool {
        self.identity(self.dom(f)) == f
    }
    /// `f ; g`, if `cod f = dom g`.
    pub fn then(&self, f: u32, g: u32) -> Option<u32> {
        self.data.compose[f as usize * self.morphism_count() + g as usize]
    }
    /// The morphisms with domain `object`, in increasing order.
    pub fn leaving(&self, object: u32) -> &[u32] {
        &self.leaving[object as usize]
    }
}
