# Fidelity comparison: Laplacian-Neg-Log

Auditor: codex. Date: 2026-11-24.

## Premises first

Source reconstruction (written before opening note body or Lean): GPV, `literature/books/GomesPimentelVoskanyan2016.pdf`, Section 5.7, Theorem 5.14 and its proof (printed p.58), takes a positive smooth density m on the periodic space-time cylinder and uses w(x,t)=-ln m(x,T-t). At each fixed time the ordinary chain rule entails Delta(-log m)=-Delta(m)/m+|Dm|^2/m^2. The premises needed for this spatial identity are a classical second derivative at the point (locally C^2 suffices) and m>0 there; no Fokker–Planck equation, drift bound, integral bound, or uniform lower bound is needed for the identity itself. Those additional assumptions in Theorem 5.14 serve the subsequent lower-bound theorem. Section 2.2 (printed p.16) also computes a Hopf–Cole Laplacian by the classical chain rule but uses a different transform. Quantifiers: every positive twice differentiable real density and every point in its smooth domain; dimension is any finite natural dimension. The identity contains no arbitrary constants or existence witnesses. The bibliography key GPV identifies this local book.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | Finite Euclidean dimension of the spatial chain rule; zero dimension is harmless (all derivative terms vanish). |
| `w : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | `plan.md` section 14 permits the explicit Euclidean calculus setting; replacing a fixed-time smooth periodic density by an arbitrary locally C² function is justified by the local proof below. |
| `x : EuclideanSpace ℝ (Fin d)` | source | The calculation is at each spatial point. |
| `hpos : 0 < w x` | source | The source takes a strictly positive density before applying the real logarithm. |
| `hw : ContDiffAt ℝ 2 w x` | ruled | `plan.md` section 14: local C² regularity is sufficient for the same Euclidean chain rule; the proof below checks this weakening of the source's smoothness assumptions. |

No project-defined structure or bundle occurs, and no additional implicit nontrivial hypothesis is hidden in the signature. The Euclidean instances, real scalar field, and finite orthonormal basis are determined by the carrier.

## Source against note; note against Lean

The source uses the differential computation inside a larger Fokker–Planck lower-bound argument. The note explicitly identifies this isolated computation, states its local Euclidean premises, and does not claim to prove Theorem 5.14's lower bound. This is an inline source calculation, not a claim that the source prints a separately numbered theorem with this name. The citation's section number is inaccurate: printed p.58 is **section 5.7**, not 5.5. The theorem number, page, transformation, and cited book identify the intended passage unambiguously.

The current declaration in `lean/PDEBase/HamiltonJacobi/HopfCole.lean:60` has exactly the note's two conclusions: a `HasGradientAt` witness and the Laplacian identity. The independent target in `Challenges/PDEBase/HamiltonJacobi/HopfCole.lean:26` has the identical binders and conclusion and imports only Mathlib. `ContDiffAt ℝ 2` is local twice continuous differentiability, not only a scalar second directional derivative. The Laplacian is the Euclidean trace; the squared norm is the real Euclidean gradient norm, giving the correct coefficient and sign.

Independent proof sketch for the section-14 generalization: continuity and positivity at x give a neighborhood where w>0. On that neighborhood the chain rule gives Du=-Dw/w. Differentiating once more at x gives D²u=-(D²w)/w+(Dw tensor Dw)/w². Its orthonormal trace is -Delta(w)/w+|Dw|²/w², and the gradient identity gives the desired squared norm. This argument uses only local C² regularity and makes no use of periodicity, time reversal, a drift, or the Fokker–Planck equation.

## Definitions, dependence, and adversarial checks

There are no existential constants or chosen witnesses beyond the explicitly prescribed gradient vector; it depends only on w and x. `HasGradientAt` asserts genuine differentiability. Local C² and positivity guarantee genuine first and second derivatives for w and -log(w), so neither `gradient` nor the Laplacian is used at a junk derivative. The denominator w(x) is nonzero. Although `Real.log` is total outside the positive half-line, the calculation is confined to the neighborhood where it equals the ordinary real logarithm. No integral is present. The constant function w=1 at every x and every d satisfies all hypotheses and gives 0=0; d=0 is also a legitimate zero-dimensional identity.

Definition checks: **body PASS**, as the upstream gradient and Laplacian are the standard derivative and trace in this finite-dimensional setting; **carrier PASS**, Euclidean real space; **representatives PASS**, all functions are pointwise functions and no quotient representative is selected; **characterization PASS**, the `HasGradientAt` conjunct certifies the intended derivative; **arbitrary-choice independence PASS**, no `Classical.choose` or fallback is used in the statement. The target is the actual announced local identity, not a replacement for the lower-bound theorem. Each hypothesis has ordinary calculus meaning. Compact-support density, L-infinity duality, vector-valued Banach hypotheses, and L1 weak compactness traps are inapplicable.

## Mechanical warnings

The read-only `mfg.py coherence` run reported no warning for this statement and no nullary-Prop warning in its closure. Its nonzero exit concerned stale global book/status generated outputs, not this theorem. No build or kernel recheck was performed by this audit; the inspection establishes statement fidelity and checks the existing proof's mathematical mechanism.

Verdict: PASS

The note and challenge express the source's local Hopf–Cole computation correctly, with justified local Euclidean generalization and no junk-value loophole. Correct the section locator from 5.5 to 5.7 in a later authorized documentation change.
