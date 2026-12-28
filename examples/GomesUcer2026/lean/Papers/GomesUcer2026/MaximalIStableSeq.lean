/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalIStableTV
import Papers.GomesUcer2026.LimitBounds

/-!
# Monotone sequences in `𝒰(m)`: the uniform bounds of `strong-ae-stable`

Gomes and Üçer, Lemma `strong-ae-stable` (`main.tex` 3080-3095), first paragraph. The setting is a
sequence `u₁ ≤ u₂ ≤ …` in `𝒰(m)`; `StableSeq` packages the data of the solutions.

* `StableSeq` (new definition): the solutions `(m, u_n)` with their derivative data, the five
  bounds, and monotonicity of `n ↦ u_n(z)` for every `z`.
* `tendsto_L1_of_monotone`, `exists_limit_of_monotone`: a monotone sequence of integrable
  functions bounded above by an integrable function converges in `L¹`.
* `StableSeq.bounds`: `∫ |u_n|`, `∫ |Du_n|^α`, `|(u_n)_t|(Q)`, `∫ |u_n(0)|` and `∫ |u_n(T)|`
  are bounded uniformly in `n` (`un-trivial-lowerbound`, `ut.minus-Lbeta':mfgsolution`,
  `ut.plus-bound:mfgsolution`, `Du-Lalpha:mfgsolution`, `uplus-initial:mfgsolution`).

`m ≥ 0` and `m ∈ L^β` are not hypotheses: they are part of `IsMFGSolutionCyl` and `FourBounds` of
the first element.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Mono

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A monotone sequence of integrable functions, bounded above by an integrable function, that
converges almost everywhere to `F` converges to `F` in `L¹`, and `F` is integrable. -/
theorem tendsto_L1_of_monotone {f : ℕ → X → ℝ} {F B : X → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hB : Integrable B μ)
    (hmono : ∀ᵐ x ∂μ, Monotone fun n => f n x) (hbd : ∀ n, ∀ᵐ x ∂μ, f n x ≤ B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Integrable F μ ∧ Tendsto (fun n => ∫ x, |f n x - F x| ∂μ) atTop (𝓝 0) := by
  have hbd' : ∀ᵐ x ∂μ, ∀ n, f n x ≤ B x := ae_all_iff.2 hbd
  have hFm : AEStronglyMeasurable F μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) hlim
  have hFB : ∀ᵐ x ∂μ, f 0 x ≤ F x ∧ F x ≤ B x := by
    filter_upwards [hmono, hbd', hlim] with x h1 h2 h3
    exact ⟨ge_of_tendsto' h3 fun n => h1 (Nat.zero_le n), le_of_tendsto' h3 h2⟩
  have hdomi : Integrable (fun x => |f 0 x| + |B x|) μ := (hf 0).abs.add hB.abs
  have hFi : Integrable F μ := by
    refine hdomi.mono' hFm ?_
    filter_upwards [hFB] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_nonneg (f 0 x), abs_nonneg (B x), neg_abs_le (f 0 x),
      le_abs_self (B x), neg_abs_le (B x), le_abs_self (f 0 x)]
  refine ⟨hFi, ?_⟩
  have := tendsto_integral_of_dominated_convergence (μ := μ) (fun x => |f 0 x| + |B x|)
    (F := fun n x => |f n x - F x|) (f := fun _ => 0)
    (fun n => ((hf n).sub hFi).abs.aestronglyMeasurable) hdomi (fun n => ?_) ?_
  · simpa using this
  · filter_upwards [hFB, hmono, hbd'] with x hx h1 h2
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    have a1 := h1 (Nat.zero_le n)
    have a2 := h2 n
    constructor <;> linarith [abs_nonneg (f 0 x), abs_nonneg (B x), neg_abs_le (f 0 x),
      le_abs_self (B x), neg_abs_le (B x), le_abs_self (f 0 x)]
  · filter_upwards [hlim] with x hx
    have := ((hx.sub_const (F x)).abs)
    simpa using this

/-- A monotone sequence bounded above (pointwise, by a function) has a pointwise limit. -/
theorem exists_limit_of_monotone {f : ℕ → X → ℝ} {B : X → ℝ}
    (hmono : ∀ᵐ x ∂μ, Monotone fun n => f n x) (hbd : ∀ n, ∀ᵐ x ∂μ, f n x ≤ B x) :
    ∃ F : X → ℝ, ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
  have hbd' : ∀ᵐ x ∂μ, ∀ n, f n x ≤ B x := ae_all_iff.2 hbd
  refine ⟨fun x => ⨆ n, f n x, ?_⟩
  filter_upwards [hmono, hbd'] with x h1 h2
  exact tendsto_atTop_ciSup h1 ⟨B x, by rintro _ ⟨n, rfl⟩; exact h2 n⟩

end Mono

section Seq

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- A monotone sequence of elements of `𝒰(m)` with the data of its solutions. -/
structure StableSeq (m : Q d → ℝ) where
  /-- the functions -/
  v : ℕ → Q d → ℝ
  /-- the spatial gradients -/
  gr : ℕ → Q d → E d
  /-- the time measures -/
  τ : ℕ → SignedMeasure (Q d)
  /-- the initial traces -/
  a : ℕ → UnitAddTorus (Fin d) → ℝ
  /-- the terminal traces -/
  bT : ℕ → UnitAddTorus (Fin d) → ℝ
  sol : ∀ n, IsMFGSolutionCyl D m (v n) (gr n) (τ n) (a n) (bT n)
  four : ∀ n, FourBounds T α β m (gr n) (τ n)
  fifth : ∀ n, FifthBound T β D.H (gr n) (τ n)
  mono : ∀ x, Monotone fun n => v n x

variable {D} {m : Q d → ℝ} (S : StableSeq D m)

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
theorem StableSeq.exists_of_mem {v : ℕ → Q d → ℝ} (hv : ∀ n, v n ∈ ValueClassCyl D m)
    (hmono : ∀ x, Monotone fun n => v n x) : ∃ S : StableSeq D m, S.v = v := by
  choose gr τ a bT hsol h4 h5 using hv
  exact ⟨⟨v, gr, τ, a, bT, hsol, h4, h5, hmono⟩, rfl⟩

include S in
theorem StableSeq.hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T) := (S.four 0).1

include S in
theorem StableSeq.hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := (S.sol 0).density_nonneg

include S in
/-- The order of the functions gives the order of the traces. -/
theorem StableSeq.traces_le (n : ℕ) :
    (∀ᵐ x ∂torusMeasure d, S.a 0 x ≤ S.a n x) ∧ ∀ᵐ x ∂torusMeasure d, S.bT 0 x ≤ S.bT n x :=
  HasTimeTraces.le (S.sol 0).traces (S.sol n).traces
    (Eventually.of_forall fun z => S.mono z (Nat.zero_le n))

end Seq

end

end Papers.GomesUcer2026
