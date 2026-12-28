# Fidelity comparison: Riesz-Thorin-Interpolation

Auditor: codex. Date: 2026-11-23.

## Source premises reconstructed before Lean inspection

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 4.32, printed p.117, in `literature/books/foundations/Brezis2011.pdf`; canonical key `brezisFunctionalAnalysisSobolev2010` checked against bibliography (the key's 2010 suffix is not the publication year). Citation metadata was inspected for identification; this reconstruction was written before opening the note body, implementation, or challenge.

Fix any measure space (Omega,M,mu) of finite total measure. Chapter 4 starts with real-valued Lp spaces, functions identified almost everywhere, and sigma-finiteness; finite total measure supplies that condition here. Let T: L1(Omega)->L1(Omega) be a bounded real-linear operator, with M1 its operator norm. Assume the same operator sends Linfinity(Omega) to Linfinity(Omega), boundedly, with norm Minfinity. The inclusion Linfinity -> L1 is legitimate because the measure is finite. For every 1<p<infinity, T maps Lp into itself boundedly, and its operator norm Mp satisfies Mp <= M1^(1/p) Minfinity^(1/p'), where 1/p+1/p'=1. This is a single operator on compatible realizations of functions, not two unrelated endpoint operators. Endpoint bounds are exact norms; they may be zero. The resulting Lp operator may depend on the measure, T and p, and the bound has no extra constant or dependence on an input f. The endpoint cases p=1,infinity are already hypotheses, not additional interpolation conclusions.

The source statement and exponent placement were also visually checked on printed p.117, PDF page 132. Only after the preceding reconstruction was saved did I read the note body, `lean/AnalysisBase/Lp/RieszThorin.lean`, and `Challenges/AnalysisBase/Lp/RieszThorin.lean`.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `α` | typing | Universe bookkeeping, with no cardinality restriction. |
| `{α : Type*}` | source | The source's arbitrary underlying set Ω. |
| `[MeasurableSpace α]` | source | The sigma-algebra of the measure space. |
| `{μ : Measure α}` | source | Its measure. |
| `[IsFiniteMeasure μ]` | source | Explicit hypothesis μ(Ω)<∞ in Theorem 4.32. |
| `{p : ℝ≥0∞}` | source | The arbitrary interpolated exponent. |
| `{q : ℝ≥0∞}` | source | The source's conjugate exponent p'. |
| `[Fact (1 ≤ p)]` | typing | Supplies the Lp normed-space instance; logically redundant from hp. |
| `[ENNReal.HolderConjugate p q]` | source | The source's relation 1/p+1/q=1. |
| `HolderConjugate.inv_add_inv_eq_inv` | source | The sole underlying HolderTriple field is exactly p⁻¹+q⁻¹=1⁻¹, not an extra assumption. |
| `hp : 1 < p` | source | Strict lower endpoint for interpolation. |
| `hp_top : p ≠ ∞` | source | Strict upper endpoint for interpolation. |
| `T₁ : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ` | source | The bounded real-linear operator on L1. |
| `T_top : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ` | source | The bounded restriction of the same operator to Linfinity. |
| `hT` (endpoint compatibility) | source | Equality of the source's single operator on the overlap, expressed across separate quotient types. |
| `f : α → ℝ` quantified in hT | source | Every common representative on which endpoint actions must agree. |
| `hf₁ : MemLp f 1 μ` quantified in hT | typing | Allows conversion of f into the L1 quotient; follows from hf_top and finite μ. |
| `hf_top : MemLp f ∞ μ` quantified in hT | source | Compatibility on the whole Linfinity subspace. |
| Existential `Tₚ : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` | source | The resulting bounded restriction of T to Lp. |
| `f : α → ℝ` quantified in the conclusion's agreement condition | source | Agreement holds for every input in Lp. |
| `hf₁ : MemLp f 1 μ` quantified in the conclusion | typing | Converts f into the L1 quotient; automatic from hfₚ for finite μ and p≥1. |
| `hfₚ : MemLp f p μ` quantified in the conclusion | source | The arbitrary Lp input. |
| `Tₚ f =ᵐ[μ] T₁ f` | source | The new operator is the restriction of the given T, not merely an operator with a small norm. |
| `‖Tₚ‖ ≤ ‖T₁‖^(1/p.toReal) * ‖T_top‖^(1/q.toReal)` | source | The exact sharp norm estimate in Theorem 4.32. |

There is no project-defined structure or bundle in the statement or its definition closure. `ContinuousLinearMap`, `Lp`, `MemLp`, `Fact`, and `HolderConjugate` are upstream Mathlib constructions. The operator bundles impose precisely linearity and continuity; there is no hidden positivity, compactness, finite rank or contraction condition. The extra detail about the upstream Holder field is included to rule out concealed exponent restrictions.

## Source against note; note against Lean and challenge

The note correctly identifies Brezis Theorem 4.32 and the sharp factor 1. Problem 22 is only a secondary reference: its displayed estimate has the weaker factor 2, which is not being substituted for the theorem's factor 1. The note's same-space, L1-to-L1 and Linfinity-to-Linfinity setting is the one printed in the source. The explanatory mention of Fourier transforms should not be read as proving the more general two-measure-space or mixed-exponent Riesz-Thorin theorem; the Statement makes its narrower source scope explicit.

The two endpoint operators encode the same T faithfully. In a finite measure space Linfinity⊆Lp⊆L1 for 1≤p<∞. In particular, the explicitly quantified `hf₁` does not shrink either overlap: every allowed hf_top or hfₚ has such an L1 proof. Every Lp equivalence class has a representative admitting `MemLp`, so agreement on the quantified representatives is agreement on all Lp classes. Existence of Tₚ together with agreement is consequently equivalent to saying the original T restricts to a bounded operator on Lp. Choosing Tₚ=0 cannot satisfy the target for an arbitrary nonzero T₁.

Production and independent challenge signatures coincide. The implementation defines the action on simple functions from T_top, proves agreement with T₁ using hT, obtains the sharp bound, and continuously extends it to Lp. It then proves agreement with T₁ on all Lp by continuity of the finite-measure inclusion and density. The target contains neither a pre-assumed interpolated norm estimate nor a disguised theorem-valued hypothesis.

Independent mathematical check: complexify the real endpoint operator. At L1 its norm is preserved by averaging the absolute real part of rotations; at Linfinity use the supremum over phases (a countable dense set of phases suffices for almost-everywhere bounds). For simple functions f and dual tests g, the analytic strip family with reciprocal exponents varying affinely gives the three-lines bound M1^(1/p) Minfinity^(1/q). Lp-Lq dual testing yields this same bound for Tf, and density extends the operator. The continuous inclusion Lp->L1 identifies the extension with T₁. Thus there is no unjustified extra factor from real-to-complex passage. This is the ordinary full argument for the stated endpoint setting, not a proof by the desired assertion itself.

## Definitions, dependence, vacuity and junk values

Definition-body and carrier checks pass. `Lp ℝ p μ` is the normed space of almost-everywhere classes of real functions of finite p-norm; `MemLp.toLp` maps a valid representative into that class. In this Mathlib pin `MemLp f p μ` means `eLpNorm f p μ < ∞`, and non-AE-strongly-measurable functions have eLpNorm infinity. `HolderConjugate p q` unfolds to p⁻¹+q⁻¹=1. With 1<p<∞, it forces 1<q<∞ and both p.toReal and q.toReal strictly positive. `Fact (1≤p)` contains no new mathematical assumption, because hp implies it.

Representative-independence and characterization checks pass: all function equalities are almost everywhere and every conversion is through a supplied `MemLp` proof. Altering a representative on a null set changes neither the operator nor its norm. Choice check passes: Tₚ is existential, but its agreement on the whole Lp space fixes it uniquely. The proof may choose representatives or an extension construction without altering the assertion.

The operator witness depends only on α, its sigma-algebra, μ, the compatible endpoint operators, and p (q is uniquely determined by p). It is chosen before the universally quantified input f. There is no hidden dependence of the sharp norm constant on f, dimension, the total measure, or the space. Both exponents are positive, so zero endpoint norms are legitimate: their real powers are zero, not a 0^0 fallback. If T_top=0, its agreement with T₁ on dense simple functions forces T₁=0; if T₁=0 then hT forces T_top=0. In either case the zero interpolated operator gives the correct estimate. `toReal ∞=0` and division by zero cannot arise because hp and hp_top, together with conjugacy, exclude them. The public target has no derivative or Bochner integral.

Non-vacuity: on a one-point probability space choose p=q=2 and both endpoint operators to be the identity. Then Tₚ is the identity and the sharp bound is 1≤1. Zero measure, empty underlying spaces and the zero operator are also valid, harmless boundary cases. The p=1 and p=∞ results are the original hypotheses, so the strict interpolation range omits no endpoint promised by the source. There is no claim that the full dual of Linfinity is L1; dual testing uses the interior conjugate pair only. Compact-support, vector-valued target and L1 weak-subsequence traps do not occur.

## Mechanical checks and verdict

`python3 tools/mfg.py coherence` emitted no warning for this statement or argument-free `Prop` in its closure. It exited 1 solely because the built book is out of date. The GPSM15/GPSM16 open-task warnings and 331 upstream declarations lacking notes were separate repository-wide findings. No build, recording command, or generated-file update was run. No other comparison was read.

Verdict: PASS

The note and independent Lean target faithfully express Brezis Theorem 4.32, including compatibility of endpoint operators, all input quantifiers, and the exact norm bound. No excess hypothesis, weakened target or junk-value loophole was found.

