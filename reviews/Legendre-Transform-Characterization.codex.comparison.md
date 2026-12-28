# Fidelity comparison: Legendre-Transform-Characterization

## Source reconstruction — recorded before reading Lean

Source: `literature/books/Tran2021/appendix-L-characterization.tex:20–47`, cited as `tranHamiltonJacobiEquationsTheory2021`. The source text was read in the main checkout because this worktree has no literature directory.

Theorem C.1: Cvx(Rⁿ) consists of lower semicontinuous extended-real convex functions, including constants ±∞; the source explicitly says only the constant −∞ may take −∞. For every self-map T on that class satisfying T(Tφ)=φ for all φ and reversing pointwise order for every pair, there exist c₀∈R, v₀∈Rⁿ and a symmetric invertible n×n real matrix B, simultaneously for all φ,x, with (Tφ)(x)=φ*(Bx+v₀)+v₀·x+c₀. φ*(q)=sup_y(y·q−φ(y)). No continuity, affine-action law, or normalization of T is an assumption. The printed theorem gives no explicit positive-dimension bound; the proof uses affine geometry in dimension n+1.

Verdict: PASS

The conclusion has the required uniform symmetric invertible matrix and affine terms. The involution bundle contains exactly class preservation, involutivity, and order reversal, with no affine-action or representation hypothesis hidden inside it.

## Source against note; note against Lean

The source's class description needs its accompanying convention that only the constant −∞ may take −∞. This is explicitly recorded as misprint 34 and finding `TRAN-APP-C-CVX-CLASS` in `paper_registry/misprints/Tran2021.md`; the note names that corrected reading. `CvxClass` in `lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:40` enforces convexity, lower semicontinuity, and the no-partial-bottom condition. It includes both constant infinities, as the source needs.

The note explicitly states n≥1 and gives the reason for excluding zero dimension. The printed result fails at n=0: on the resulting extended-real chain, T(r)=−r/2 for r≥0 and T(r)=−2r for r<0, with swapped endpoints, is an order-reversing involution, but cannot be c₀−r. This is a disclosed dimension restriction under `plan.md`, section 7; section 14 does not require a false endpoint. The source and note otherwise agree.

`lean/AnalysisBase/Convex/LegendreCharacterization.lean:34` and the target at `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean:177` have matching signatures. The order ∃c₀,v₀,B, ∀φ∈Cvx, ∀x is essential and is preserved. The extended ambient domain of T is harmless: only class members are supplied to it, and its class-preservation clause permits iterating it there. Any map on the class extends to all functions by assigning arbitrary values off the class; no regularity of that extension is assumed.

## Binder and bundle inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `hn : 1 ≤ n` | ruled (plan.md, section 7, disclosed restriction; false zero-dimensional endpoint) |
| `T`, an ambient function on extended-real functions | typing |
| `hT : IsOrderReversingInvolution T` | source |
| hT clause 1: every `φ ∈ CvxClass n` has `T φ ∈ CvxClass n` | source |
| hT clause 2: every `φ ∈ CvxClass n` has `T (T φ) = φ` | source |
| hT clause 3: universal `φ` in order reversal | source |
| hT clause 3: universal `ψ` in order reversal | source |
| hT clause 3: `φ ∈ CvxClass n` | source |
| hT clause 3: `ψ ∈ CvxClass n` | source |
| hT clause 3: `φ ≤ ψ` implies `T ψ ≤ T φ` | source |
| Class clause: `ERealConvex φ` | source |
| Class clause: `LowerSemicontinuous φ` | source |
| Class clause: never bottom or identically bottom | standing |
| Convexity binder `u` (spatial point) | source |
| Convexity binder `v` (spatial point) | source |
| Convexity scalar `t : ℝ` | source |
| Convexity bounds `0 ≤ t` and `t ≤ 1` | source |
| Convexity excludes opposite-infinity pairs in either order | standing |
| Existential `c₀ : ℝ` | source |
| Existential `v₀ : Rⁿ` | source |
| Existential `B : Matrix (Fin n) (Fin n) ℝ` | source |
| Conclusion `IsUnit B.det` | source |
| Conclusion `B.transpose = B` | source |
| Universal conclusion function `φ` | source |
| Conclusion hypothesis `φ ∈ CvxClass n` | source |
| Universal conclusion point `x` | source |
| Supremum variable `y` in the conjugate | source |


## Definition, vacuity and witness checks

The conjugate in `lean/AnalysisBase/Spec/Convex/Basic.lean` is sup_y(p(y)−φ(y)) in EReal. `euclideanLegendre` supplies the inner-product dual functional, and real symmetry gives y·x as printed. `matMulVec` is ordinary matrix multiplication through the canonical coordinate equivalence. These definitions have the correct bodies and carriers, are independent of representatives, and do not choose a supporting point. Finite real affine terms cannot form an undefined opposite-infinity sum. Complete-lattice suprema retain ±∞ rather than coercing them to zero.

For class characterization, ordinary epigraph convexity on functions never taking bottom agrees with the displayed EReal convex inequality; lower semicontinuity and the explicit constant-bottom case recover the source's intended class. The pathological function φ(0)=−∞, φ=+∞ elsewhere is excluded, as it must be: its conjugate is identically +∞ and biconjugate identically −∞. This independently confirms the recorded correction.

The Legendre transform itself satisfies the assumptions by order reversal and finite-dimensional biconjugacy, with B=I, v₀=0, c₀=0. Thus hT is satisfiable. The constants and matrix depend only on T and dimension, not on φ or x. There is no assumed affine representation, so the headline is not a weak substitute. No junk derivative, integral, division, infinite-dimensional dual identification or weak L¹ compactness enters.

## Mechanical checks

`mfg.py coherence` emitted no statement warnings, including no argument-free `Prop` warning. It reported an out-of-date `docs/ledger.csv` (1445 notes, one problem) and an aggregate upstream-note count; no records were rewritten. This audit checks source fidelity, not a fresh build. No other auditor's comparison was read. The form is checked with `mfg.py audit-form`.
