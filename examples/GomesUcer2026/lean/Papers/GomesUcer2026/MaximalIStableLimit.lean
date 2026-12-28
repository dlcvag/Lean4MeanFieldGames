/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalIStableUniform
import Papers.GomesUcer2026.LimitExtract
import AnalysisBase.BoundedVariation.CylinderCompactness
import AnalysisBase.BoundedVariation.CylinderBVStableCongr
import AnalysisBase.BoundedVariation.CylinderBVStableDefect

/-!
# The limit of a monotone sequence in `𝒰(m)`: weak limits, traces, endpoint data

Gomes and Üçer, Lemma `strong-ae-stable` (`main.tex` 3080-3095), second paragraph: from the
uniform bounds, `u_n → u_∞` weakly-* in `BV(Q)`, `Du_n ⇀ Du_∞` weakly in `L^α`.

`StableLimit S w` (new definition) records, along one subsequence `k`:

* the `L¹` convergence of `u_{k n}` to `w`, the weak `L^α` limit `h` of the gradients and the
  limit `σ` of the time measures against `C¹` tests (`anisotropic_compactness`), with
  `HasAnisotropicBV T w h σ` and the averaged traces `(a₀, b₀)` of `w`;
* the weak-* limit `A` of the initial traces `u_{k n}(0)` as a signed measure on `𝕋ᵈ`
  (`exists_subseq_signedMeasure_weakStar`);
* the `L¹` limit `βT` of the terminal traces, which exists because they are monotone and
  bounded by `u_T`.

The terminal traces of `u_n` are all different, while `endpoint_defect_limit` has one trace
`bT`; this is why `endpoint_defect_limit_var` (`CylinderBVStableDefect`) was added to the library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Limit

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  {D : Data d T α β b g} {m : Q d → ℝ} (S : StableSeq D m)

/-- The spatial gradients as elements of `L^α`. -/
def StableSeq.gL (n : ℕ) : Lp (E d) (ENNReal.ofReal α) (cylinderMeasure d T) :=
  (S.four n).2.1.toLp (S.gr n)

theorem StableSeq.gL_ae (n : ℕ) : (S.gL n : Q d → E d) =ᵐ[cylinderMeasure d T] S.gr n :=
  MemLp.coeFn_toLp _

include S in
theorem StableSeq.traces_succ :
    (∀ᵐ x ∂torusMeasure d, ∀ n, S.a n x ≤ S.a (n + 1) x) ∧
      ∀ᵐ x ∂torusMeasure d, ∀ n, S.bT n x ≤ S.bT (n + 1) x := by
  have h : ∀ n, (∀ᵐ x ∂torusMeasure d, S.a n x ≤ S.a (n + 1) x) ∧
      ∀ᵐ x ∂torusMeasure d, S.bT n x ≤ S.bT (n + 1) x := fun n =>
    HasTimeTraces.le (S.sol n).traces (S.sol (n + 1)).traces
      (Eventually.of_forall fun z => S.mono z (Nat.le_succ n))
  exact ⟨ae_all_iff.2 fun n => (h n).1, ae_all_iff.2 fun n => (h n).2⟩

variable [Fact (1 ≤ ENNReal.ofReal α)]

/-- The convergence modes in the limit passage of `strong-ae-stable`, along one subsequence. -/
structure StableLimit (w : Q d → ℝ) where
  /-- the subsequence -/
  k : ℕ → ℕ
  strict : StrictMono k
  /-- the weak limit of the gradients -/
  h : Lp (E d) (ENNReal.ofReal α) (cylinderMeasure d T)
  /-- the limit of the time measures -/
  σ : SignedMeasure (Q d)
  bv : HasAnisotropicBV T w h σ
  /-- the averaged traces of the limit -/
  a₀ : UnitAddTorus (Fin d) → ℝ
  b₀ : UnitAddTorus (Fin d) → ℝ
  traces : HasTimeTraces T w a₀ b₀
  bulk : Tendsto (fun n => ∫ z, |S.v (k n) z - w z| ∂cylinderMeasure d T) atTop (𝓝 0)
  grad_weak : ∀ ℓ : StrongDual ℝ (Lp (E d) (ENNReal.ofReal α) (cylinderMeasure d T)),
    Tendsto (fun n => ℓ (S.gL (k n))) atTop (𝓝 (ℓ h))
  time_tests : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
    Tendsto (fun n => ∫ᵛ z, φ.toCylinder z ∂•(S.τ (k n))) atTop (𝓝 (∫ᵛ z, φ.toCylinder z ∂•σ))
  /-- the weak-* limit of the initial traces -/
  A : SignedMeasure (UnitAddTorus (Fin d))
  A_weak : ∀ ψ : C(UnitAddTorus (Fin d), ℝ),
    Tendsto (fun n => ∫ x, ψ x * S.a (k n) x ∂torusMeasure d) atTop (𝓝 (∫ᵛ x, ψ x ∂•A))
  /-- the `L¹` limit of the terminal traces -/
  βT : UnitAddTorus (Fin d) → ℝ
  βT_int : Integrable βT (torusMeasure d)
  βT_L1 : Tendsto (fun n => ∫ x, |S.bT (k n) x - βT x| ∂torusMeasure d) atTop (𝓝 0)

include S in
/-- **The limit passage of `strong-ae-stable`**: compactness, traces, endpoint data. -/
theorem StableSeq.exists_limit {w : Q d → ℝ}
    (hlim : ∀ᵐ z ∂cylinderMeasure d T, Tendsto (fun n => S.v n z) atTop (𝓝 (w z))) :
    Nonempty (StableLimit S w) := by
  set μ := cylinderMeasure d T with hμ
  have hα1 : 1 < ENNReal.ofReal α := ENNReal.one_lt_ofReal.2 D.hα
  have hα0 : 0 < α := by linarith [D.hα]
  obtain ⟨C, hC0, hCb⟩ := S.uniform
  obtain ⟨B, hBi, hB⟩ := S.upper
  obtain ⟨hwi, hL1⟩ := tendsto_L1_of_monotone (μ := μ) (f := S.v) (F := w) (B := B)
    (fun n => (S.sol n).value_bv.2.1) hBi (Eventually.of_forall fun z => S.mono z) hB hlim
  -- the norms of the gradients in `L^α`
  have hg : ∀ n, ‖S.gL n‖ ≤ C ^ (1 / α) := fun n => by
    refine norm_le_of_integral_le hα0 (S.gL n) ?_
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hCb n).2.1
    filter_upwards [S.gL_ae n] with z hz
    rw [hz]
  have hBV : ∀ n, HasAnisotropicBV T (S.v n) (S.gL n) (S.τ n) := fun n =>
    hasAnisotropicBV_congr_grad (S.sol n).value_bv (S.gL_ae n).symm
  -- compactness
  obtain ⟨k1, v', h, σ, hk1, hbv', hL1', hgw, hσ⟩ :=
    anisotropic_compactness (T := T) hα1 ENNReal.ofReal_lt_top S.v S.gL S.τ hBV
      ⟨C + C ^ (1 / α) + C, fun n => by
        obtain ⟨c1, -, c3, -, -⟩ := hCb n
        have := hg n
        linarith⟩
  -- `v' = w` almost everywhere
  have hv'i : Integrable v' μ := hbv'.2.1
  have hle : ∀ n, (∫ z, |v' z - w z| ∂μ) ≤
      (∫ z, |S.v (k1 n) z - v' z| ∂μ) + ∫ z, |S.v (k1 n) z - w z| ∂μ := fun n => by
    have hi1 : Integrable (fun z => |S.v (k1 n) z - v' z|) μ :=
      ((S.sol (k1 n)).value_bv.2.1.sub hv'i).abs
    have hi2 : Integrable (fun z => |S.v (k1 n) z - w z|) μ :=
      ((S.sol (k1 n)).value_bv.2.1.sub hwi).abs
    rw [← integral_add hi1 hi2]
    refine integral_mono (hv'i.sub hwi).abs (hi1.add hi2) fun z => ?_
    have h1 := abs_sub_le (v' z) (S.v (k1 n) z) (w z)
    rw [abs_sub_comm (v' z) (S.v (k1 n) z)] at h1
    exact h1
  have hzero : (∫ z, |v' z - w z| ∂μ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using hL1'.add (hL1.comp hk1.tendsto_atTop)) hle
  have hae : v' =ᵐ[μ] w := by
    have h0 : (∫ z, |v' z - w z| ∂μ) = 0 :=
      le_antisymm hzero (integral_nonneg fun _ => abs_nonneg _)
    have := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (hv'i.sub hwi).abs).1 h0
    filter_upwards [this] with z hz
    have : v' z - w z = 0 := abs_eq_zero.1 hz
    linarith
  have hbvw : HasAnisotropicBV T w h σ := HasAnisotropicBV.congr_ae hbv' hae
  obtain ⟨a₀, b₀, htr, -, -⟩ := bv_time_trace_green w h σ hbvw
  -- the initial traces as measures
  have hainteg : ∀ n, Integrable (S.a n) (torusMeasure d) := fun n => (S.sol n).traces.2.2.1
  have hR5 : ∀ n, ((torusMeasure d).withDensityᵥ (S.a (k1 n))).variation.real univ ≤ C :=
    fun n => by
    rw [measureReal_def, variation_withDensity_toReal (hainteg _)]
    exact (hCb _).2.2.2.1
  obtain ⟨k2, A, hk2, hA⟩ := exists_subseq_signedMeasure_weakStar
    (fun n => (torusMeasure d).withDensityᵥ (S.a (k1 n))) (C := C) hR5
  have hinit : ∀ ψ : C(UnitAddTorus (Fin d), ℝ),
      Tendsto (fun n => ∫ x, ψ x * S.a (k1 (k2 n)) x ∂torusMeasure d) atTop
        (𝓝 (∫ᵛ x, ψ x ∂•A)) := by
    intro ψ
    obtain ⟨M, hM⟩ := (isCompact_univ (X := UnitAddTorus (Fin d))).exists_bound_of_continuousOn
      ψ.continuous.continuousOn
    refine (hA ψ).congr (fun n => ?_)
    exact integral_withDensityᵥ_bounded (hainteg _) ψ.continuous.aestronglyMeasurable
      (C := M) (Eventually.of_forall fun x => hM x (mem_univ x))
  -- the terminal traces
  obtain ⟨K, -, hK⟩ := exists_bound_uT D
  have hbmono := S.traces_succ.2
  have hbmono' : ∀ᵐ x ∂torusMeasure d, Monotone fun n => S.bT n x := by
    filter_upwards [hbmono] with x hx
    exact monotone_nat_of_le_succ hx
  have hbbd : ∀ n, ∀ᵐ x ∂torusMeasure d, S.bT n x ≤ (fun _ => K) x := fun n => by
    filter_upwards [(S.sol n).terminal_le] with x hx
    exact hx.trans ((le_abs_self _).trans (hK x))
  obtain ⟨βT, hβlim⟩ := exists_limit_of_monotone hbmono' hbbd
  obtain ⟨hβi, hβL1⟩ := tendsto_L1_of_monotone (μ := torusMeasure d) (f := S.bT) (F := βT)
    (B := fun _ => K) (fun n => (S.sol n).traces.2.2.2.1) (integrable_const K) hbmono' hbbd hβlim
  refine ⟨{
    k := fun n => k1 (k2 n)
    strict := hk1.comp hk2
    h := h
    σ := σ
    bv := hbvw
    a₀ := a₀
    b₀ := b₀
    traces := htr
    bulk := hL1.comp (hk1.comp hk2).tendsto_atTop
    grad_weak := fun ℓ => (hgw ℓ).comp hk2.tendsto_atTop
    time_tests := fun φ hφ => (hσ φ hφ).comp hk2.tendsto_atTop
    A := A
    A_weak := hinit
    βT := βT
    βT_int := hβi
    βT_L1 := hβL1.comp (hk1.comp hk2).tendsto_atTop }⟩

end Limit

end

end Papers.GomesUcer2026
