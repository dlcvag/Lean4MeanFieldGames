# Claude audit of Smooth-Periodic-Cube-Derivatives

## Premises (source first)
The note lists Brezis (`brezisFunctionalAnalysisSobolev2010`, file `literature/books/foundations/Brezis2011.pdf` present) as background only; its Fidelity says no source prints the statement, so it is compared against standard mathematics. Standard fact: let φ : ℝ^d → ℝ be C^∞. The i-th partial derivative ∂_i φ(x) is Dφ(x)e_i, the Fréchet derivative applied to the i-th standard basis vector. The Fréchet derivative of a map between finite-dimensional spaces does not depend on which (equivalent) norm is used, so computing it with the Euclidean norm or with the supremum norm on the same coordinate vectors gives the same linear map, hence the same value on e_i. Quantifiers: every d, every smooth periodic φ, every i, every x.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ (implicit) | standing | dimension |
| φ : SmoothPeriodic d | standing | a smooth integer-periodic test function; its fields below |
| SmoothPeriodic field toFun | standing | φ : ℝ^d → ℝ on Euclidean space |
| SmoothPeriodic field smooth | standing | φ is C^∞ (`ContDiff ℝ ∞`); this is what makes both derivatives genuine |
| SmoothPeriodic field periodic | standing | integer periodicity; not needed for this identity, part of the object |
| i : Fin d | standing | coordinate index (0-based in Lean, 1..d in the note) |
| x : Fin d → ℝ | standing | the point, given in coordinate space |

## Definitions used
`partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1)` (`lean/AnalysisBase/Spec/Domains/Torus.lean:31`): the Euclidean Fréchet derivative applied to e_i. `SmoothPeriodic` (`lean/AnalysisBase/Spec/Domains/Torus.lean:55`) bundles `toFun`, `smooth`, `periodic`, as in the table.

## Note against Lean (and challenge)
Lean: `theorem SmoothPeriodic.cube_partialDeriv (φ : SmoothPeriodic d) (i : Fin d) (x : Fin d → ℝ) : partialDeriv i φ (WithLp.toLp 2 x) = fderiv ℝ (fun y : Fin d → ℝ => φ (WithLp.toLp 2 y)) x (Pi.basisFun ℝ (Fin d) i)`. The challenge `Challenges/AnalysisBase/Domains/CubeTorus.lean:120` states it verbatim. Left: the Euclidean ∂_i φ at the point `toLp 2 x`. Right: the Fréchet derivative, on the supremum-norm space `Fin d → ℝ`, of φ ∘ toLp at x, applied to the standard basis vector e_i. This is the note's statement, for every d, φ, i, x.

## Constants and witnesses
None: a pointwise identity.

## Junk values and vacuity
Both sides use `fderiv`, which is 0 where a function isn't differentiable. That trap does not apply: φ is C^∞ on Euclidean space (field `smooth`), and φ ∘ toLp is C^∞ as the composition with a continuous linear equivalence (`SmoothPeriodic.cube_smooth`), so both `fderiv`s are genuine derivatives at every x. Without that, a non-differentiable function would make both sides 0 and the identity junk; here it is not. Hypotheses are satisfiable (the zero function, or any trigonometric polynomial, is a `SmoothPeriodic d`). For d = 0, `Fin 0` is empty, so the statement is vacuously quantified over i, which is the correct reading.

## Readability and weak target
A bridge lemma between the Euclidean and the supremum-norm coordinate conventions of the library; stated in standard language as "∂_i φ(x) = Dφ(x) e_i in either norm". It does not stand in for a larger theorem.

## Mechanical warnings
`mfg.py coherence` prints no warning for this note.

Verdict: PASS
