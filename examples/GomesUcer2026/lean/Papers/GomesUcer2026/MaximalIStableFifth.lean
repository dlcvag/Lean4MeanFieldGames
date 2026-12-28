/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalIStableFour
import Papers.GomesUcer2026.FifthLimit

/-!
# The fifth bound in the limit of `strong-ae-stable`

Gomes and Üçer, Lemma `strong-ae-stable` (`main.tex` 3098-3105): `u_∞` satisfies
`integrability.further.H`, "in an analogous way to the corresponding argument in the proof of
Theorem `weak.exists`". The pointwise chain of `main.tex` 3099-3104, with `(u_n)_t` the absolutely
continuous part of the time measure,

`-(u_n)_t + H(Du_∞,0) + D_pH(Du_∞,0)·(Du_n - Du_∞) ≤ -(u_n)_t + H(Du_n,0)
   ≤ H(Du_n,0) - H(Du_n,m) ≤ C (|Du_n|^{α(β-1)/β} + m^{β-1} + V)`,

uses the convexity of `H(·,0)` (`H_zero_tangent`), the Hamilton-Jacobi inequality of `u_n` and
the assumption `eq:high-order-p.has-no-m` (`DensityDeviation`, an assumption of the paper's lemma).
The right-hand side is bounded in `L^{β'}`, so the positive parts converge weakly in `L^{β'}`; the
limit dominates `-σ + H(Du_∞,0) dz` (`nonneg_of_limit_tests`), and the positive Jordan part has an
`L^{β'}` density (`positive_density_of_domination`).

* `gdomF`: the majorant for a plain gradient field (the Sobolev version is `gdom`).
* `nonneg_of_sing_add`: `0 ≤ τ + N dz` from `0 ≤ τ^s` and `τ^ac + N ≥ 0`.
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

section Aux

variable {d : ℕ} {T : ℝ}

/-- `0 ≤ τ + N dz` when the singular part is nonnegative and `τ^ac + N ≥ 0` almost
everywhere. -/
theorem nonneg_of_sing_add {μ : Measure (Q d)} [IsFiniteMeasure μ] (τ : SignedMeasure (Q d))
    (hsing : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart μ A) {N : Q d → ℝ}
    (hN : Integrable N μ) (hac : ∀ᵐ z ∂μ, 0 ≤ τ.rnDeriv μ z + N z) :
    0 ≤ τ + μ.withDensityᵥ N := by
  have hrn : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ μ
  have hdec : τ.singularPart μ + μ.withDensityᵥ (τ.rnDeriv μ) = τ :=
    SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ) (μ := μ)
  rw [VectorMeasure.le_iff]
  intro A hA
  have e : τ A = τ.singularPart μ A + ∫ z in A, τ.rnDeriv μ z ∂μ := by
    conv_lhs => rw [← hdec]
    rw [VectorMeasure.add_apply, withDensityᵥ_apply hrn hA]
  have h1 : 0 ≤ ∫ z in A, (τ.rnDeriv μ z + N z) ∂μ :=
    setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hac)
  rw [integral_add hrn.integrableOn hN.integrableOn] at h1
  simp only [VectorMeasure.coe_zero, Pi.zero_apply, VectorMeasure.coe_add, Pi.add_apply]
  rw [withDensityᵥ_apply hN hA, e]
  have := hsing A hA
  linarith

end Aux

section Majorant

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- The majorant `C (|p|^{α(β-1)/β} + m^{β-1} + V)` of `H(p,0) - H(p,m)` for a plain gradient
field `p` (the Sobolev version is `gdom`). New definition. -/
def gdomF (C' : ℝ) (m : Q d → ℝ) (p : Q d → E d) (z : Q d) : ℝ :=
  C' * (‖p z‖ ^ (α * ((β - 1) / β)) + ‖m z‖ ^ (β - 1) + D.V z)

theorem gdomF_nonneg {C' : ℝ} (hC' : 0 < C') (m : Q d → ℝ) (p : Q d → E d) (z : Q d)
    (hV : 0 ≤ D.V z) : 0 ≤ gdomF D C' m p z := by
  unfold gdomF
  positivity

theorem memLp_gdomF (C' : ℝ) {m : Q d → ℝ} {p : Q d → E d}
    (hp : MemLp p (ENNReal.ofReal α) (cylinderMeasure d T))
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    MemLp (gdomF D C' m p) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  have hβ1 := D.hβ
  have hα1 := D.hα
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  set s : ℝ := α * ((β - 1) / β) with hs
  have hs0 : 0 < s := mul_pos hα0 (div_pos (by linarith) hβ0)
  have h1 : MemLp (fun z => ‖p z‖ ^ s) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
    have h := hp.norm.norm_rpow_div (ENNReal.ofReal s)
    rw [ENNReal.toReal_ofReal hs0.le, ← ENNReal.ofReal_div_of_pos hs0] at h
    have e : α / s = bp β := by
      rw [hs, bp]; field_simp
    rw [e] at h
    simpa only [norm_norm] using h
  have h2 : MemLp (fun z => ‖m z‖ ^ (β - 1)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    memLp_norm_rpow_conj hβ1 hm
  exact ((h1.add h2).add D.potential).const_mul C'

theorem integral_gdomF_le {C' : ℝ} (hC' : 0 < C') {m : Q d → ℝ} {p : Q d → E d}
    (hp : MemLp p (ENNReal.ofReal α) (cylinderMeasure d T))
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) {Cg : ℝ}
    (h1 : (∫ z, ‖p z‖ ^ α ∂cylinderMeasure d T) ≤ Cg) :
    (∫ z, (gdomF D C' m p z) ^ bp β ∂cylinderMeasure d T) ≤
      (3 * C') ^ bp β * (Cg + (∫ z, ‖m z‖ ^ β ∂cylinderMeasure d T) + D.C) := by
  have hβ1 := D.hβ
  have hα1 := D.hα
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hq1 : 1 ≤ bp β := (bp_gt_one hβ1).le
  have e1 : ∀ z, (‖p z‖ ^ (α * ((β - 1) / β))) ^ bp β = ‖p z‖ ^ α := fun z => by
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1; rw [bp]; field_simp
  have e2 : ∀ z, (‖m z‖ ^ (β - 1)) ^ bp β = ‖m z‖ ^ β := fun z => by
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1; rw [bp]; field_simp
  have hpi : Integrable (fun z => ‖p z‖ ^ α) (cylinderMeasure d T) := by
    have := hp.integrable_norm_rpow'
    rwa [ENNReal.toReal_ofReal hα0.le] at this
  have hmi : Integrable (fun z => ‖m z‖ ^ β) (cylinderMeasure d T) := by
    have := hm.integrable_norm_rpow'
    rwa [ENNReal.toReal_ofReal hβ0.le] at this
  have hVi : Integrable (fun z => D.V z ^ bp β) (cylinderMeasure d T) := by
    refine (integrable_V_pow D).congr ?_
    filter_upwards [D.potential_one] with z hz
    rw [Real.norm_of_nonneg (by linarith)]
  have hbound : Integrable (fun z => (3 * C') ^ bp β *
      (‖p z‖ ^ α + ‖m z‖ ^ β + D.V z ^ bp β)) (cylinderMeasure d T) :=
    ((hpi.add hmi).add hVi).const_mul _
  have hle : (∫ z, (gdomF D C' m p z) ^ bp β ∂cylinderMeasure d T) ≤
      ∫ z, (3 * C') ^ bp β * (‖p z‖ ^ α + ‖m z‖ ^ β + D.V z ^ bp β)
        ∂cylinderMeasure d T := by
    refine integral_mono_of_nonneg ?_ hbound ?_
    · filter_upwards [D.potential_one] with z hz
      exact Real.rpow_nonneg (gdomF_nonneg D hC' m p z (by linarith)) _
    · filter_upwards [D.potential_one] with z hz
      have hV0 : 0 ≤ D.V z := by linarith
      have hC := hC'
      have ha : 0 ≤ ‖p z‖ ^ (α * ((β - 1) / β)) := Real.rpow_nonneg (norm_nonneg _) _
      have hb' : 0 ≤ ‖m z‖ ^ (β - 1) := Real.rpow_nonneg (norm_nonneg _) _
      have := rpow_sum_three_le ha hb' hV0 hq1
      rw [e1, e2] at this
      unfold gdomF
      rw [Real.mul_rpow hC.le (by positivity), Real.mul_rpow (by norm_num) hC.le]
      have hCq : 0 ≤ C' ^ bp β := Real.rpow_nonneg hC.le _
      calc C' ^ bp β * (‖p z‖ ^ (α * ((β - 1) / β)) + ‖m z‖ ^ (β - 1) + D.V z) ^ bp β
          ≤ C' ^ bp β * (3 ^ bp β * (‖p z‖ ^ α + ‖m z‖ ^ β + D.V z ^ bp β)) :=
            mul_le_mul_of_nonneg_left this hCq
        _ = 3 ^ bp β * C' ^ bp β * (‖p z‖ ^ α + ‖m z‖ ^ β + D.V z ^ bp β) := by ring
  refine hle.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  have iab : Integrable (fun z => ‖p z‖ ^ α + ‖m z‖ ^ β) (cylinderMeasure d T) := hpi.add hmi
  rw [integral_add iab hVi, integral_add hpi hmi]
  have e4 : (∫ z, D.V z ^ bp β ∂cylinderMeasure d T) ≤ D.C := D.potential_bound
  linarith

end Majorant

section Fifth

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  {D : Data d T α β b g} {m : Q d → ℝ} {S : StableSeq D m} {w : Q d → ℝ}
  [Fact (1 ≤ ENNReal.ofReal α)]

include S in
/-- **The fifth bound for the limit** (`main.tex` 3098-3105; `integrability.further.H`). The
assumption `eq:high-order-p.has-no-m` (`DensityDeviationWith D C'`, any constant `C' > 0`: the
statement of `FifthBound` does not depend on the constant) is used, as in the paper. -/
theorem StableLimit.fifthBound {C' : ℝ} (hC' : 0 < C') (hdev : DensityDeviationWith D C')
    (L : StableLimit S w) :
    FifthBound T β D.H (L.h : Q d → E d) L.σ := by
  have hα1 := D.hα
  have hβ1 := D.hβ
  haveI hcj : (ENNReal.ofReal (bp β)).HolderConjugate (ENNReal.ofReal β) :=
    (holder_bp D.hβ).symm
  haveI hcja : (ENNReal.ofReal α).HolderConjugate (ENNReal.ofReal α.conjExponent) :=
    (Real.HolderConjugate.conjExponent D.hα).ennrealOfReal
  haveI : Fact (1 ≤ ENNReal.ofReal α.conjExponent) :=
    ⟨by rw [ENNReal.one_le_ofReal]; exact (Real.HolderConjugate.conjExponent D.hα).symm.lt.le⟩
  haveI : IsSeparable (cylinderMeasure d T) := isSeparable_of_sigmaFinite _
  haveI hfβ : Fact (1 ≤ ENNReal.ofReal β) := fact_one_le_ofReal_of D D.hβ.le
  haveI : Fact (1 ≤ ENNReal.ofReal (bp β)) := fact_one_le_ofReal_of D (bp_gt_one D.hβ).le
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := Fact.out
  have hgm : MemLp (L.h : Q d → E d) (ENNReal.ofReal α) (cylinderMeasure d T) := Lp.memLp _
  have hHint := integrable_H_zero D hgm
  refine ⟨hHint, ?_⟩
  set μ := cylinderMeasure d T with hμ
  set Hf : Q d → ℝ := fun z => D.H z (L.h z) 0 with hHf
  set Gz : Q d → E d := fun z => D.G z (L.h z) 0 with hGzdef
  have hGz : MemLp Gz (ENNReal.ofReal α.conjExponent) μ := memLp_G_zero D hgm
  have hgn : ∀ n, MemLp (S.gr (L.k n)) (ENNReal.ofReal α) μ := fun n => (S.four (L.k n)).2.1
  have hrn : ∀ n, Integrable ((S.τ (L.k n)).rnDeriv μ) μ := fun n =>
    SignedMeasure.integrable_rnDeriv _ _
  -- the sequences of the paper
  set hn : ℕ → Q d → ℝ := fun n z => -((S.τ (L.k n)).rnDeriv μ z) + Hf z +
    inner ℝ (Gz z) (S.gr (L.k n) z - L.h z) with hhn
  set pn : ℕ → Q d → ℝ := fun n z => max (hn n z) 0 with hpn
  -- the chain of inequalities `h_n ≤ g_n`
  have hpt : ∀ n, ∀ᵐ z ∂μ, pn n z ≤ gdomF D C' m (S.gr (L.k n)) z := fun n => by
    filter_upwards [H_zero_tangent D, (S.sol (L.k n)).hj_le, hdev, S.hm0, D.potential_one]
      with z htan hj hd hm hV
    have hdz := hd (S.gr (L.k n) z) (Real.toNNReal (m z))
    rw [Real.coe_toNNReal _ hm] at hdz
    have htz := htan (L.h z) (S.gr (L.k n) z)
    have hg0 := gdomF_nonneg D hC' m (S.gr (L.k n)) z (by linarith)
    have hgd : gdomF D C' m (S.gr (L.k n)) z = C' * (‖S.gr (L.k n) z‖ ^ (α * ((β - 1) / β)) +
        (m z) ^ (β - 1) + D.V z) := by
      unfold gdomF; rw [Real.norm_of_nonneg hm]
    rw [hgd] at hg0 ⊢
    refine max_le ?_ hg0
    have habs := (abs_le.1 hdz).1
    simp only [hhn, hHf, hGzdef]
    linarith
  -- measurability and membership of `h_n` and `h_n^+`
  have hhm : ∀ n, AEStronglyMeasurable (hn n) μ := fun n =>
    ((hrn n).aestronglyMeasurable.neg.add hHint.aestronglyMeasurable).add
      (hGz.aestronglyMeasurable.inner ((hgn n).aestronglyMeasurable.sub
        hgm.aestronglyMeasurable))
  have hpm : ∀ n, MemLp (pn n) (ENNReal.ofReal (bp β)) μ := fun n => by
    refine MemLp.mono' (memLp_gdomF D C' (hgn n) S.hm)
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable (hhm n)) ?_
    filter_upwards [hpt n, D.potential_one] with z hz hV
    have : 0 ≤ pn n z := le_max_right _ _
    rw [Real.norm_of_nonneg this]
    exact hz
  have hpn0 : ∀ n, 0 ≤ pn n := fun n z => le_max_right _ _
  set posL : ℕ → CylinderLp d T (ENNReal.ofReal (bp β)) := fun n => (hpm n).toLp (pn n)
    with hposL
  have hposL_ae : ∀ n, (posL n : Q d → ℝ) =ᵐ[μ] pn n := fun n => MemLp.coeFn_toLp _
  -- the uniform bound of `h_n^+` in `L^{β′}`
  obtain ⟨Cu, hCu0, hCb⟩ := S.uniform
  have hbp0 : 0 < bp β := bp_pos D.hβ
  set Bnd : ℝ := (3 * C') ^ bp β * (Cu + (∫ z, ‖m z‖ ^ β ∂μ) + D.C) with hBnd
  have hnorm : ∀ n, ‖posL n‖ ≤ Bnd ^ (1 / bp β) := fun n => by
    refine norm_le_of_integral_le hbp0 (posL n) ?_
    have hG := integral_gdomF_le D hC' (hgn n) S.hm (hCb (L.k n)).2.1
    have hgi : Integrable (fun z => ‖gdomF D C' m (S.gr (L.k n)) z‖ ^ bp β) μ := by
      have := (memLp_gdomF D C' (hgn n) S.hm).integrable_norm_rpow'
      rwa [ENNReal.toReal_ofReal hbp0.le] at this
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z =>
      Real.rpow_nonneg (norm_nonneg _) _) hgi ?_) ?_
    · filter_upwards [hposL_ae n, hpt n] with z h1 h2
      rw [h1]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hbp0.le
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact h2.trans (le_abs_self _)
    · refine le_trans (le_of_eq (integral_congr_ae ?_)) hG
      filter_upwards [D.potential_one] with z hV
      rw [Real.norm_of_nonneg (gdomF_nonneg D hC' m _ z (by linarith))]
  -- weak extraction of the limit `g` of the positive parts
  obtain ⟨k', Gl, hk', hGl⟩ := exists_weak_subseq μ (p := ENNReal.ofReal (bp β))
    (ENNReal.one_lt_ofReal.2 (bp_gt_one D.hβ)) ENNReal.ofReal_ne_top posL hnorm
  have hposL0 : ∀ n, 0 ≤ᵐ[μ] posL n := fun n => by
    filter_upwards [hposL_ae n] with z hz
    rw [hz]; exact hpn0 n z
  have hGl0 : 0 ≤ᵐ[μ] Gl := ae_nonneg_of_weak (p := ENNReal.ofReal (bp β)) (ENNReal.ofReal β)
    (μ := μ) (g := fun n => posL (k' n)) (v := Gl) hGl (fun n => hposL0 _)
  -- the test functions against `D_pH(Du,0)`
  have hΨ : ∀ φ : C1PeriodicTest d,
      MemLp (fun z => φ.toCylinder z • Gz z) (ENNReal.ofReal α.conjExponent) μ := fun φ => by
    obtain ⟨K, hK⟩ := exists_ae_bound_of_memLp_top (φ.toCylinder_memLp_top T)
    refine MemLp.mono' (hGz.norm.const_mul K)
      ((φ.toCylinder_memLp_top T).aestronglyMeasurable.smul hGz.aestronglyMeasurable) ?_
    filter_upwards [hK] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have mulφ : ∀ (φ : C1PeriodicTest d) {f : Q d → ℝ}, Integrable f μ →
      Integrable (fun z => f z * φ.toCylinder z) μ := fun φ f hf => by
    obtain ⟨K, hK⟩ := exists_ae_bound_of_memLp_top (φ.toCylinder_memLp_top T)
    exact (hf.bdd_mul (φ.toCylinder_memLp_top T).aestronglyMeasurable hK).congr
      (Eventually.of_forall fun z => mul_comm _ _)
  -- the sequence `N_n` and its limit `N = g - H(Du,0)`
  set Nn : ℕ → Q d → ℝ := fun n z => pn (k' n) z - Hf z -
    inner ℝ (Gz z) (S.gr (L.k (k' n)) z - L.h z) with hNn
  set N : Q d → ℝ := fun z => Gl z - Hf z with hN
  have hGlint : Integrable Gl μ := (Lp.memLp Gl).integrable hq1
  have hNi : Integrable N μ := hGlint.sub hHint
  have hinner_int : ∀ n, Integrable (fun z => inner ℝ (Gz z) (S.gr (L.k n) z - L.h z)) μ :=
    fun n => integrable_inner_of_memLp hGz ((hgn n).sub hgm) D.hα
  have hNni : ∀ n, Integrable (Nn n) μ := fun n =>
    (((hpm _).integrable hq1).sub hHint).sub (hinner_int _)
  have hnn : ∀ n, 0 ≤ S.τ (L.k (k' n)) + μ.withDensityᵥ (Nn n) := fun n => by
    refine nonneg_of_sing_add _ (S.sol _).hj_singular_nonneg (hNni n) (Eventually.of_forall fun z => ?_)
    have := le_max_left (hn (k' n) z) 0
    simp only [hNn, hhn, hpn] at this ⊢
    linarith
  have h2 : ∀ φ : C1PeriodicTest d, Tendsto (fun n => ∫ z, Nn n z * φ.toCylinder z ∂μ) atTop
      (𝓝 (∫ z, N z * φ.toCylinder z ∂μ)) := by
    intro φ
    have hφm : MemLp φ.toCylinder (ENNReal.ofReal β) μ :=
      (φ.toCylinder_memLp_top T).mono_exponent le_top
    have t1 := tendsto_pairing_of_weak (p := ENNReal.ofReal (bp β)) (q := ENNReal.ofReal β)
      (g := fun n => posL (k' n)) (v := Gl) hGl hφm
    have t1' : Tendsto (fun n => ∫ z, pn (k' n) z * φ.toCylinder z ∂μ) atTop
        (𝓝 (∫ z, Gl z * φ.toCylinder z ∂μ)) :=
      t1.congr (fun n => integral_congr_ae (by
        filter_upwards [hposL_ae (k' n)] with z hz
        rw [hz]))
    have t2 := tendsto_inner_pairing_of_weak (p := ENNReal.ofReal α)
      (q := ENNReal.ofReal α.conjExponent) (g := fun n => S.gL (L.k (k' n)))
      (v := L.h) (fun ℓ => (L.grad_weak ℓ).comp hk'.tendsto_atTop) (hΨ φ)
    have t2' : Tendsto (fun n => ∫ z, inner ℝ (S.gr (L.k (k' n)) z) (φ.toCylinder z • Gz z) ∂μ)
        atTop (𝓝 (∫ z, inner ℝ (L.h z) (φ.toCylinder z • Gz z) ∂μ)) :=
      t2.congr (fun n => integral_congr_ae (by
        filter_upwards [S.gL_ae (L.k (k' n))] with z hz
        rw [hz]))
    have hI1 : ∀ n, Integrable (fun z => pn (k' n) z * φ.toCylinder z) μ := fun n =>
      mulφ φ ((hpm _).integrable hq1)
    have hI2 : Integrable (fun z => Hf z * φ.toCylinder z) μ := mulφ φ hHint
    have hI3 : ∀ n, Integrable (fun z => inner ℝ (S.gr (L.k (k' n)) z)
        (φ.toCylinder z • Gz z)) μ := fun n =>
      (integrable_inner_of_memLp (hΨ φ) (hgn _) D.hα).congr
        (Eventually.of_forall fun z => real_inner_comm _ _)
    have hI4 : Integrable (fun z => inner ℝ (L.h z) (φ.toCylinder z • Gz z)) μ :=
      (integrable_inner_of_memLp (hΨ φ) hgm D.hα).congr
        (Eventually.of_forall fun z => real_inner_comm _ _)
    have key : ∀ n, ∫ z, Nn n z * φ.toCylinder z ∂μ =
        ((∫ z, pn (k' n) z * φ.toCylinder z ∂μ) - ∫ z, Hf z * φ.toCylinder z ∂μ) -
        ((∫ z, inner ℝ (S.gr (L.k (k' n)) z) (φ.toCylinder z • Gz z) ∂μ) -
          ∫ z, inner ℝ (L.h z) (φ.toCylinder z • Gz z) ∂μ) := fun n => by
      have j1 : Integrable (fun z => pn (k' n) z * φ.toCylinder z - Hf z * φ.toCylinder z) μ :=
        (hI1 n).sub hI2
      have j2 : Integrable (fun z => inner ℝ (S.gr (L.k (k' n)) z) (φ.toCylinder z • Gz z) -
          inner ℝ (L.h z) (φ.toCylinder z • Gz z)) μ := (hI3 n).sub hI4
      rw [← integral_sub (hI1 n) hI2, ← integral_sub (hI3 n) hI4, ← integral_sub j1 j2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hNn, inner_smul_right, inner_sub_right]
      rw [real_inner_comm (S.gr (L.k (k' n)) z) (Gz z), real_inner_comm (L.h z) (Gz z)]
      ring
    have hlimeq : ∫ z, N z * φ.toCylinder z ∂μ =
        ((∫ z, Gl z * φ.toCylinder z ∂μ) - ∫ z, Hf z * φ.toCylinder z ∂μ) -
        ((∫ z, inner ℝ (L.h z) (φ.toCylinder z • Gz z) ∂μ) -
          ∫ z, inner ℝ (L.h z) (φ.toCylinder z • Gz z) ∂μ) := by
      rw [sub_self, sub_zero, ← integral_sub (mulφ φ hGlint) hI2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hN]
      ring
    rw [hlimeq]
    exact (((t1'.sub (tendsto_const_nhds (x := ∫ z, Hf z * φ.toCylinder z ∂μ))).sub
      (t2'.sub (tendsto_const_nhds (x := ∫ z, inner ℝ (L.h z) (φ.toCylinder z • Gz z) ∂μ)))).congr
      (fun n => (key n).symm))
  -- the domination `-σ + H(Du,0) dz ≤ g dz`
  have hdom0 := nonneg_of_limit_tests D.hT L.σ L.bv.2.2.2.1
    (fun φ hφ => (L.bv.2.2.2.2.1 φ hφ).1) N hNi (fun n => S.τ (L.k (k' n))) Nn hNni
    (fun n φ hφ => ((S.sol (L.k (k' n))).value_bv.2.2.2.2.1 φ hφ).1) hnn
    (fun φ hφ => (L.time_tests φ hφ).comp hk'.tendsto_atTop) h2
  have hdom : (-L.σ + μ.withDensityᵥ Hf) ≤ μ.withDensityᵥ Gl := by
    rw [VectorMeasure.le_iff]
    intro A hA
    have h := (VectorMeasure.le_iff.1 hdom0) A hA
    have hsub : μ.withDensityᵥ N = μ.withDensityᵥ Gl - μ.withDensityᵥ Hf :=
      withDensityᵥ_sub' hGlint hHint
    rw [hsub] at h
    simp only [VectorMeasure.coe_zero, Pi.zero_apply, VectorMeasure.coe_add, Pi.add_apply,
      VectorMeasure.coe_sub, Pi.sub_apply, VectorMeasure.coe_neg, Pi.neg_apply] at h ⊢
    linarith
  obtain ⟨h, hh, hmem, hpos⟩ := positive_density_of_domination hq1
    (-L.σ + μ.withDensityᵥ Hf) (Gl : Q d → ℝ) (Lp.memLp Gl) hGl0 hdom
  exact ⟨h, hh.mono fun z hz => hz.1, hmem, hpos⟩

end Fifth


end

end Papers.GomesUcer2026
