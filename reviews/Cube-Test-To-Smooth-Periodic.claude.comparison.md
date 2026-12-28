# Audit of Cube-Test-To-Smooth-Periodic (claude)

Fingerprint audited: `3b692792472f44102cb091d5d5c4aa022d85965a8cc4a540ff77cf65f0267b5b`

## Premises from the source
The cited source is Brezis (2011), read in `literature/`; it prints no such statement (periodicity appears only in Exercise 4.18 and Example 7 of Section 8.4). The note says plainly that this is a project lemma with no printed source. The intended mathematics, written before reading the Lean: let d in N and phi : R^d -> R be C^infinity and Z^d-periodic, phi(x + k) = phi(x) for all k in Z^d, x in R^d. R^d is carried by two models, coordinate space with the sup norm and Euclidean space; they have the same points and the identity between them is a continuous linear isomorphism. Then the same function, read on Euclidean R^d, is a smooth periodic test function, with the same values, and its partial derivative in direction e_i equals D phi(x) e_i. Smoothness is C^infinity (not real-analytic), all d (d = 0 allowed), all i and x.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | any d |
| phi : (Fin d -> R) -> R | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | real-valued, on sup-norm coordinate space |
| hφ : ContDiff R ((⊤ : ℕ∞) : ℕ∞ω) phi | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | C^infinity (the coercion of ⊤ in ℕ∞, i.e. `∞`, not the analytic `ω`); needed for the conclusion field `smooth` |
| hper : ∀ k : Fin d -> Z, ∀ x, phi (x + k) = phi x | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | integer periodicity; needed for the conclusion field `periodic` |
| SmoothPeriodic.toFun (field of the witness ψ) | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | the Euclidean function; pinned down by the first conjunct |
| SmoothPeriodic.smooth : ContDiff R ∞ toFun (field of the witness) | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | C^infinity on Euclidean space, matching the note's "smooth periodic test function" |
| SmoothPeriodic.periodic : IsPeriodic toFun (field of the witness) | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | `∀ k x, toFun (x + toLp 2 (fun i => k i)) = toFun x`, integer periodicity on Euclidean space |
| i : Fin d (conclusion) | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | every coordinate |
| x : Fin d -> R (conclusion) | ruled (plan.md section 7, "Restricted statements and project lemmas", owner decision of 22 November 2026) | every point |

The structure's fields occur in the conclusion (an existential), not as hypotheses, so no hypothesis is hidden in a bundle. `partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1)`.

## Source against note
Nothing printed; the note is an honest project lemma, tagged `project-lemma`.

## Note against Lean
`lean/AnalysisBase/Domains/CubeTorus.lean:133`, identical to the target in `Challenges/AnalysisBase/Domains/CubeTorus.lean`: `∃ ψ : SmoothPeriodic d, (∀ x, ψ (WithLp.toLp 2 x) = φ x) ∧ (∀ i x, partialDeriv i ψ (WithLp.toLp 2 x) = fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i))`. The note's items 1 and 2 match, with "coordinate identification" = `WithLp.toLp 2` and e_i = `Pi.basisFun ℝ (Fin d) i` = `Pi.single i 1`, which corresponds to `EuclideanSpace.single i 1` under toLp. The smoothness exponent is C^infinity as in the note.

## Proof sketch (project lemma)
Take ψ.toFun = φ ∘ ofLp. ofLp : EuclideanSpace → (Fin d → ℝ) is a continuous linear equivalence, so ψ is C^infinity; ψ(y + toLp k) = φ(ofLp y + k) = φ(ofLp y), so ψ is periodic; ψ(toLp x) = φ x. By the chain rule, fderiv ψ (toLp x) v = fderiv φ x (ofLp v), and ofLp (EuclideanSpace.single i 1) = Pi.single i 1 = Pi.basisFun i. fderiv here is a genuine derivative because φ is C^infinity, hence differentiable everywhere.

## Conclusion dependence
The witness ψ depends only on φ (it is unique, by the first conjunct); no constants.

## Vacuity and junk values
Hypotheses satisfiable (constants, x ↦ sin(2π x_1)). The derivative conclusion is not a junk `fderiv = 0` identity: both sides are genuine derivatives since both functions are differentiable.

## Readability
Standard; the two coordinate models are explained in the note.

## Weak target
Not a stand-in: it is the full bridge (values and first derivatives) the note promises.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement. Its only failures were repository-wide (the built book edition is out of date).

Verdict: PASS
