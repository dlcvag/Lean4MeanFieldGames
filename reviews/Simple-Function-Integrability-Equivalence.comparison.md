# Fidelity comparison: Simple-Function-Integrability-Equivalence

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

Friedman, literature/books/foundations/Friedman1982.pdf, PDF page 25 (two-page scan), printed pp. 42–43, Definition 2.6.1/Theorem 2.6.1, visually inspected: on a measure space (X,S,μ), f is extended-real-valued and measurable. Its integrability is existence of a sequence of integrable simple functions f_n which is Cauchy in mean (∀ε>0 eventually ∫|f_n−f_m|<ε) and converges a.e. to f. Replacing a.e. convergence by convergence in measure gives the same class. The proof selects a subsequence converging a.e. and identifies the two limits. It deduces f is finite a.e. on p. 43. No finite-measure or σ-finite assumption is introduced here. Real-valued f and completed/a.e. measurability will need explicit comparison.

Verdict: PASS — Both existential approximation conditions and Bochner integrability agree, including for general measures and a.e. measurable real-valued functions.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| α : Type* | typing | Measure-space carrier |
| [MeasurableSpace α] | standing | Friedman measure space |
| μ : Measure α | source | Arbitrary positive measure |
| f : α→ℝ | ruled | plan.md §7, owner decision of 22 November 2026 on explicitly described restrictions, and plan.md section 14 for a.e. representatives; proof below |
| TFAE condition 2: s : ℕ→SimpleFunc α ℝ | source | Existential approximating sequence |
| TFAE condition 2: n : ℕ | typing | Sequence index |
| TFAE condition 2: Integrable (s n) μ | source | Every simple approximant integrable |
| TFAE condition 2: p : ℕ×ℕ in mean-Cauchy limit | source | Independent n,m eventually large |
| TFAE condition 2: x in integrals | typing | Integration variable |
| TFAE condition 2: a.e. x, pointwise limit | source | Friedman definition or alternative |
| TFAE condition 3: s : ℕ→SimpleFunc α ℝ | source | Existential approximating sequence |
| TFAE condition 3: n : ℕ | typing | Sequence index |
| TFAE condition 3: Integrable (s n) μ | source | Every simple approximant integrable |
| TFAE condition 3: p : ℕ×ℕ in mean-Cauchy limit | source | Independent n,m eventually large |
| TFAE condition 3: x in integrals | typing | Integration variable |
| TFAE condition 3: convergence in measure | source | Friedman definition or alternative |
| iff left: s : ℕ→SimpleFunc α ℝ | source | Existential approximating sequence |
| iff left: n : ℕ | typing | Sequence index |
| iff left: Integrable (s n) μ | source | Every simple approximant integrable |
| iff left: p : ℕ×ℕ in mean-Cauchy limit | source | Independent n,m eventually large |
| iff left: x in integrals | typing | Integration variable |
| iff left: a.e. x, pointwise limit | source | Friedman definition or alternative |
| iff right: s : ℕ→SimpleFunc α ℝ | source | Existential approximating sequence |
| iff right: n : ℕ | typing | Sequence index |
| iff right: Integrable (s n) μ | source | Every simple approximant integrable |
| iff right: p : ℕ×ℕ in mean-Cauchy limit | source | Independent n,m eventually large |
| iff right: x in integrals | typing | Integration variable |
| iff right: convergence in measure | source | Friedman definition or alternative |

## Source → note → Lean

Read `lean/AnalysisBase/Lp/MeasureComplements.lean:297` and :418, and both challenge signatures. They agree; the second proof begins `:=` followed by a term rather than `:= by`, which explains a superficial extraction difference, not a signature mismatch. `List.TFAE` is equivalence of all three propositions. The two sequence witnesses are independent existentials; neither prose nor Lean insists on one prescribed sequence for every integrable function.

Friedman starts with measurable extended-real f. The note explicitly states real-valued f and explains a.e. strong measurability instead of literal measurability. This restriction/generalization is exposed in Statement and Fidelity, admissible under the owner's 22 November ruling and section 14, not an unmentioned endpoint loss. The theorem does not claim that every extended-real function is real-valued everywhere; null exceptional values must first be replaced.

Independent proof: an integrable f has a measurable representative and simple L¹ approximants converging a.e.; these are mean-Cauchy. Conversely a mean-Cauchy sequence of integrable simple functions has an L¹ limit by completeness. Choose a rapidly L¹-Cauchy subsequence; summability and Markov's inequality imply a.e. convergence of that subsequence. An assumed a.e. limit is therefore the L¹ limit. If convergence in measure is assumed, uniqueness of limits in measure identifies f with the same L¹ limit a.e. Hence f is integrable. This uses no finiteness/σ-finiteness of μ and handles non-complete σ-algebras by a.e. representatives. It does not use the false claim that a.e. convergence alone implies global convergence in measure on an infinite-measure space.

Every difference of the explicitly integrable approximants has integrable absolute value, so none of the Cauchy integrals can be a junk zero. Both convergence predicates are insensitive to null modifications. Witness sequences depend on μ,f; no approximation rate or uniform bound independent of f is claimed. The zero function with the zero simple sequence witnesses non-vacuity even for infinite μ. Only the real scalar target occurs, so no missing Banach-target assumption is involved. There is no L∞ duality, support or weak-L¹ compactness claim. No project-defined bundle is used.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No statement-specific warning was printed. I also inspected the project definitions used here; none assumes a fixed zero-argument proposition. This is a fidelity audit, not a fresh compilation or kernel replay. No audit/approval command was run; no other comparison was read.
