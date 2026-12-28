# Fidelity audit: Weak-Limit-Inner-Pairing

## Premises and quantifiers

All nine requested notes have empty sources lists and the project-lemma tag. No printed theorem is attributed to this result; plan.md section 7 permits an independent proof sketch. 

For any measure space, any natural dimension d, and conjugate p,q in [1,infinity], let g(n),v belong to Lp with values in Euclidean real d-space. Assume convergence under every continuous real linear functional. For every fixed Lq vector field f, seek convergence of the integrated inner products. Include d=0 and both endpoint pairs. No compactness or dual-surjectivity conclusion is claimed.

Audit order disclosure: the initial note read also displayed its generated Lean signature. These premises were written before opening the implementation or challenge, but not before seeing that embedded signature. No other auditor comparison was read.

## Binder and hypothesis inventory

For these source-free auxiliary statements, `ruled` identifies the project-lemma rule, not an invented printed source. Nested quantifiers are included.

| Binder or hypothesis | Classification |
|---|---|
| Ω : Type* | typing |
| MeasurableSpace Ω | ruled (plan.md section 14, measure and target settings) |
| μ : Measure Ω | ruled (plan.md section 14, measure and target settings) |
| p : ENNReal | ruled (plan.md section 7, project lemmas) |
| q : ENNReal | ruled (plan.md section 7, project lemmas) |
| Fact (1 ≤ p) | ruled (plan.md section 7, project lemmas) |
| Fact (1 ≤ q) | ruled (plan.md section 7, project lemmas) |
| HolderConjugate p q (reciprocal exponent relation) | ruled (plan.md section 7, project lemmas) |
| d : ℕ, including zero | ruled (plan.md section 7, project lemmas) |
| g : ℕ → Lp E p μ, E=EuclideanSpace ℝ (Fin d) | ruled (plan.md section 7, project lemmas) |
| v : Lp E p μ | ruled (plan.md section 7, project lemmas) |
| hweak: convergence against every continuous real linear functional | ruled (plan.md section 7, project lemmas) |
| ℓ : StrongDual ℝ (Lp E p μ), universally quantified | ruled (plan.md section 7, project lemmas) |
| n : ℕ, sequence index in the limits | standing |
| f : Ω → E, arbitrary fixed test function | ruled (plan.md section 7, project lemmas) |
| hf : MemLp f q μ | ruled (plan.md section 7, project lemmas) |
| z : Ω under each integral | typing |

## Comparison and independent check

The note explicitly uses Euclidean real d-space; its inner-product and completeness properties are supplied by that type, not by an unmentioned assumption on an arbitrary vector target. The case d=0 is correctly trivial. The project-lemma attribution is adequate: the GomesUcer2026 reference is provenance of code, not a claim that a numbered printed theorem states this exact abstraction. There is no source citation to chase in literature. The general-measure formulation serves the PDE limit passages described in the note and is authorized by plan.md section 14.

Independent proof: for a fixed f in Lq, Hölder gives integrability of the scalar pairing with every h in Lp and the bound abs(T_f(h))≤norm(f)_q*norm(h)_p. Linearity of the integral makes T_f a continuous real linear functional. Apply hweak to T_f. This proof uses neither finite measure nor sigma finiteness, reflexivity, weak compactness or a dual representation theorem. It works for p=1,q=infinity and p=infinity,q=1. In the vector case the pointwise bound is Cauchy–Schwarz followed by Hölder.

The implementation in lean/AnalysisBase/Lp/WeakLimitPairings.lean:51 and challenge Challenges/AnalysisBase/Lp/WeakLimitPairings.lean:28 have exactly these quantifiers. f is fixed before taking the limit; there is no uniformity over moving tests and no claimed convergence rate. No existential numerical constant is returned. The functional's operator bound may depend on f and the exponents.

Definitions: Mathlib/MeasureTheory/Function/Holder.lean:149 defines lpPairing as a continuous bilinear pairing, and its following equality identifies it with the integral. MemLp gives almost-everywhere strong measurability and finite eLpNorm; Lp is the finite-norm subgroup of almost-everywhere equivalence classes. Thus integrals are genuinely integrable rather than zero fallbacks. Changing representatives of g,v or f on null sets leaves the integrals unchanged; the proof explicitly uses coeFn_toLp and integral_congr_ae. No project-defined structure or bundle occurs in the statement. No arbitrary representative choice affects the conclusion.

Vacuity check: a constant sequence g(n)=v always satisfies hweak, including nonzero v on a one-point probability space. Zero measure and zero tests give valid trivial cases. The known traps are avoided: no identification of the dual of Linfinity with L1, no inference of weak subsequences from L1 boundedness, no compact-support density assertion, and a fully specified Euclidean vector target when relevant. The statement delivers precisely its advertised pairing limit, not an existence or compactness theorem.

## Mechanical checks

The current export was confirmed before running the read-only `mfg.py coherence` check. No statement-specific warning was emitted. No nullary project Prop warning was emitted for this statement. The run also reported unrelated book mismatches, a stale ledger, and a global upstream-note coverage count; these do not establish or refute this theorem. No build, audit recording, or record repair was performed. Implementation and challenge signatures were compared as text.

Verdict: PASS
