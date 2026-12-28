/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.Biconjugation
import AnalysisBase.Convex.Conjugate
import PDEBase.HamiltonJacobi.HopfLax
import PDEBase.HamiltonJacobi.DoublingDerivatives

/-!
# The Hopf–Lax formula solves the Hamilton–Jacobi equation

For a convex, superlinear Hamiltonian `H : ℝⁿ → ℝ` with Legendre transform `L = H*` and Lipschitz
initial datum `g : ℝⁿ → ℝ`, the Hopf–Lax function `u = hopfLax L g` satisfies the Hamilton–Jacobi
equation `u_t + H(Du) = 0` at every point `(x, t) ∈ ℝⁿ × (0, ∞)` where `u` is differentiable, and
therefore solves the initial-value problem almost everywhere on `ℝⁿ × (0, ∞)` by Rademacher's
theorem.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.2, Theorem 5 (printed p. 127)
and Theorem 6 (printed p. 128), using Theorem 3 (printed p. 121) via `AnalysisBase.Convex` and
Lemmas 1–2 via `PDEBase.HamiltonJacobi.HopfLax`.

## Main declarations

* `PDEBase.HamiltonJacobi.hopfLax_solves_hamiltonJacobi`: Evans §3.3.2, Theorem 5 (p. 127).
* `PDEBase.HamiltonJacobi.hopfLax_ae_solution`: Evans §3.3.2, Theorem 6 (p. 128).
-/

open Set Filter Topology Metric MeasureTheory AnalysisBase.Convex
open scoped NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

section ConvexDuality

variable {n : ℕ}

private theorem continuous_of_convexOn_univ {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) : Continuous f :=
  continuousOn_univ.mp (hf.continuousOn isOpen_univ)

/-- For a convex, superlinear `f : ℝⁿ → ℝ` and any `q ∈ ℝⁿ`, `w ↦ ⟪q, w⟫ - f w` attains a global
maximum on `ℝⁿ`. -/
theorem exists_conjugate_maximizer {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hs : Superlinear f) (q : EuclideanSpace ℝ (Fin n)) :
    ∃ p : EuclideanSpace ℝ (Fin n), ∀ w, inner ℝ q w - f w ≤ inner ℝ q p - f p := by
  obtain ⟨M, hM⟩ := Superlinear.exists_bound hf hs (‖q‖ + 1)
  set R : ℝ := max 0 (M + f 0 + 1)
  have hR0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBall 0 R := by
    simp [R]
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin n) => inner ℝ q w - f w :=
    (innerSL ℝ q).continuous.sub (continuous_of_convexOn_univ hf)
  obtain ⟨p, hp_mem, hp_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMaxOn ⟨0, hR0⟩
      hcont.continuousOn
  refine ⟨p, fun w => ?_⟩
  by_cases hw : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  · exact hp_max hw
  · have hwR : R < ‖w‖ := by simpa using hw
    have hMR : M + f 0 + 1 ≤ R := le_max_right 0 (M + f 0 + 1)
    have hqw : inner ℝ q w ≤ ‖q‖ * ‖w‖ := real_inner_le_norm q w
    have hfw := hM w
    have h0p : inner ℝ q 0 - f 0 ≤ inner ℝ q p - f p := hp_max hR0
    simp only [inner_zero_right, zero_sub] at h0p
    linarith

private theorem conjugate_eq_coe_of_maximizer {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q p : EuclideanSpace ℝ (Fin n)}
    (hp : ∀ w, inner ℝ q w - f w ≤ inner ℝ q p - f p) :
    conjugate (fun w => (f w : EReal)) (innerSL ℝ q) =
      ((inner ℝ q p - f p : ℝ) : EReal) := by
  unfold conjugate
  apply le_antisymm
  · refine iSup_le fun w => ?_
    simpa only [innerSL_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] using hp w
  · simpa only [innerSL_apply_apply, ← EReal.coe_sub] using
      (le_iSup (fun w => ((innerSL ℝ q) w : EReal) - (f w : EReal)) p)

/-- For a convex, superlinear `f : ℝⁿ → ℝ`, its Fenchel–Legendre conjugate at `innerSL ℝ q` is the
coerced real value `(conjugate ...).toReal` (never `⊤` or `⊥`). -/
theorem conjugate_coe_toReal_of_superlinear {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hs : Superlinear f) (q : EuclideanSpace ℝ (Fin n)) :
    conjugate (fun w => (f w : EReal)) (innerSL ℝ q) =
      (((conjugate (fun w => (f w : EReal)) (innerSL ℝ q)).toReal : ℝ) : EReal) := by
  obtain ⟨p, hp⟩ := exists_conjugate_maximizer hf hs q
  rw [conjugate_eq_coe_of_maximizer hp, EReal.toReal_coe]

private theorem inner_le_conjugate_toReal {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hs : Superlinear f) (q w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ q w - f w ≤ (conjugate (fun u => (f u : EReal)) (innerSL ℝ q)).toReal := by
  have hle : ((inner ℝ q w - f w : ℝ) : EReal) ≤
      conjugate (fun u => (f u : EReal)) (innerSL ℝ q) := by
    unfold conjugate
    simpa only [innerSL_apply_apply, ← EReal.coe_sub] using
      (le_iSup (fun u => ((innerSL ℝ q) u : EReal) - (f u : EReal)) w)
  rw [conjugate_coe_toReal_of_superlinear hf hs q] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- **Evans §3.3.2, Theorem 3(i) (convexity).** The Legendre transform of a convex, superlinear
function on `ℝⁿ` is convex on `ℝⁿ`. -/
theorem convexOn_conjugate_of_superlinear {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hs : Superlinear f) :
    ConvexOn ℝ univ
      (fun q : EuclideanSpace ℝ (Fin n) =>
        (conjugate (fun w => (f w : EReal)) (innerSL ℝ q)).toReal) := by
  have hdom : {φ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) |
      conjugate (fun w => (f w : EReal)) φ < ⊤} = univ := by
    ext φ
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    set q := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
    have hφ : φ = innerSL ℝ q := by
      rw [← toDual_eq_innerSL]
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply φ).symm
    rw [hφ, conjugate_coe_toReal_of_superlinear hf hs q]
    exact EReal.coe_lt_top _
  have hproper : IsProper (fun w : EuclideanSpace ℝ (Fin n) => (f w : EReal)) :=
    ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hconv := conjugate_convex (fun w : EuclideanSpace ℝ (Fin n) => (f w : EReal)) hproper
  rw [hdom] at hconv
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simpa [map_add, map_smul] using
    hconv.2 (mem_univ (innerSL ℝ x)) (mem_univ (innerSL ℝ y)) ha hb hab

/-- **Evans §3.3.2, Theorem 3(i) (superlinearity).** The Legendre transform of a convex,
superlinear function on `ℝⁿ` is superlinear. -/
theorem superlinear_conjugate {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hs : Superlinear f) :
    Superlinear
      (fun q : EuclideanSpace ℝ (Fin n) =>
        (conjugate (fun w => (f w : EReal)) (innerSL ℝ q)).toReal) := by
  rw [Superlinear, Filter.tendsto_atTop]
  intro K
  set A : ℝ := max K 0 + 1
  have hA_pos : 0 < A := by positivity
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) A).exists_bound_of_continuousOn
      (continuous_of_convexOn_univ hf).continuousOn
  have hB_nonneg : 0 ≤ B :=
    (norm_nonneg (f 0)).trans (hB 0 (by simp [hA_pos.le]))
  rw [Filter.eventually_comap]
  filter_upwards [eventually_ge_atTop (max 1 B)] with r hr q hq
  subst hq
  have hq1 : 1 ≤ ‖q‖ := (le_max_left 1 B).trans hr
  have hqB : B ≤ ‖q‖ := (le_max_right 1 B).trans hr
  have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le zero_lt_one hq1
  set w : EuclideanSpace ℝ (Fin n) := (A / ‖q‖) • q
  have hw_mem : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) A := by
    simp only [mem_closedBall, dist_zero_right, w, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hA_pos hq_pos)]
    rw [div_mul_cancel₀ A hq_pos.ne']
  have hfw : f w ≤ B := by
    have hnorm := hB w hw_mem
    rw [Real.norm_eq_abs] at hnorm
    exact (le_abs_self (f w)).trans hnorm
  have hinner : inner ℝ q w = A * ‖q‖ := by
    simp only [w, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hconj := inner_le_conjugate_toReal hf hs q w
  rw [hinner] at hconj
  have hdiv : A - B / ‖q‖ ≤
      (conjugate (fun u => (f u : EReal)) (innerSL ℝ q)).toReal / ‖q‖ := by
    rw [le_div_iff₀ hq_pos]
    have : (A - B / ‖q‖) * ‖q‖ = A * ‖q‖ - B := by field_simp
    linarith
  have hBq : B / ‖q‖ ≤ 1 := (div_le_one hq_pos).mpr hqB
  have hKA : K + 1 ≤ A := by simp [A]
  linarith

/-- **Evans §3.3.2, Theorem 3(ii) (biconjugation).** For a convex, superlinear `f : ℝⁿ → ℝ`,
the Legendre transform of `q ↦ (conjugate f (innerSL ℝ q)).toReal` recovers `f`. -/
theorem biconjugate_eq_of_superlinear {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hs : Superlinear f) (p : EuclideanSpace ℝ (Fin n)) :
    conjugate
      (fun q : EuclideanSpace ℝ (Fin n) =>
        (((conjugate (fun w => (f w : EReal)) (innerSL ℝ q)).toReal : ℝ) : EReal))
      (innerSL ℝ p) = (f p : EReal) := by
  let F : EuclideanSpace ℝ (Fin n) → EReal := fun w => (f w : EReal)
  have hproper : IsProper F := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hdom : {w : EuclideanSpace ℝ (Fin n) | F w < ⊤} = univ := by
    ext w
    simp [F]
  have hconv : ConvexOn ℝ {w | F w < ⊤} (fun w => (F w).toReal) := by
    rw [hdom]
    simpa [F] using hf
  have hlsc : LowerSemicontinuous F :=
    (continuous_coe_real_ereal.comp (continuous_of_convexOn_univ hf)).lowerSemicontinuous
  have hfm := fenchel_moreau F hproper hconv hlsc p
  change _ = F p
  rw [← hfm]
  unfold conjugate
  symm
  refine Equiv.iSup_comp (g := fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) =>
      ((NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin n)) p) φ : EReal) -
        (⨆ x, (φ x : EReal) - F x))
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toEquiv |>.symm.trans ?_
  refine iSup_congr fun q => ?_
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toEquiv q =
      innerSL ℝ q := toDual_eq_innerSL q
  have happly : (NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin n)) p)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toEquiv q) =
      (innerSL ℝ p) q := by
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) q) p = inner ℝ p q
    simp [real_inner_comm]
  rw [happly, hdual]
  congr 1
  exact conjugate_coe_toReal_of_superlinear hf hs q

end ConvexDuality

section AttainmentAndSlopes

variable {n : ℕ}

private theorem hopfLax_term_coercive {L φ : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
    {τ M : ℝ} (hφ : LipschitzWith K φ) (hτ : 0 < τ)
    (hM : ∀ q, ((K : ℝ) + 1) * ‖q‖ - M ≤ L q) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - y‖ + φ x - τ * M ≤ τ * L (τ⁻¹ • (x - y)) + φ y := by
  have h1 : φ x - φ y ≤ (K : ℝ) * ‖x - y‖ := by
    have hd := hφ.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at hd
    exact (le_abs_self _).trans hd
  have h2 : ‖τ⁻¹ • (x - y)‖ = τ⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
  have h3 := hM (τ⁻¹ • (x - y))
  rw [h2] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hτ.le
  have h5 : τ * (((K : ℝ) + 1) * (τ⁻¹ * ‖x - y‖) - M) =
      ((K : ℝ) + 1) * ‖x - y‖ - τ * M := by field_simp
  rw [h5] at h4
  linarith

private theorem hopfLaxInf_le_term {L φ : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} {τ : ℝ}
    (hL : ConvexOn ℝ univ L) (hs : Superlinear L) (hφ : LipschitzWith K φ) (hτ : 0 < τ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    hopfLaxInf L φ x τ ≤ τ * L (τ⁻¹ • (x - y)) + φ y := by
  obtain ⟨M, hM⟩ := Superlinear.exists_bound hL hs ((K : ℝ) + 1)
  refine ciInf_le ⟨φ x - τ * M, ?_⟩ y
  rintro _ ⟨z, rfl⟩
  have hc := hopfLax_term_coercive hφ hτ hM x z
  have hn : 0 ≤ ‖x - z‖ := norm_nonneg _
  linarith

/-- Attainment of the Hopf–Lax minimum (Evans §3.3.2, Theorem 4 exercise, p. 124): for `τ > 0`,
convex superlinear `L`, and Lipschitz `φ`, there exists `z ∈ ℝⁿ` realizing `hopfLaxInf L φ x τ`. -/
theorem hopfLaxInf_attained {L φ : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} {τ : ℝ}
    (hL : ConvexOn ℝ univ L) (hs : Superlinear L) (hφ : LipschitzWith K φ) (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ z : EuclideanSpace ℝ (Fin n), hopfLaxInf L φ x τ = τ * L (τ⁻¹ • (x - z)) + φ z := by
  obtain ⟨M, hM⟩ := Superlinear.exists_bound hL hs ((K : ℝ) + 1)
  let term : EuclideanSpace ℝ (Fin n) → ℝ := fun y => τ * L (τ⁻¹ • (x - y)) + φ y
  set R : ℝ := max 0 (τ * L 0 + τ * M + 1)
  have hx_mem : x ∈ closedBall x R := by simp [R]
  have hL_cont : Continuous L := continuous_of_convexOn_univ hL
  have hφ_cont : Continuous φ := hφ.continuous
  have hterm_cont : Continuous term := by
    dsimp [term]
    fun_prop
  obtain ⟨z, _, hz_min⟩ :=
    (isCompact_closedBall x R).exists_isMinOn ⟨x, hx_mem⟩ hterm_cont.continuousOn
  have hmin_all : ∀ y, term z ≤ term y := by
    intro y
    by_cases hy : y ∈ closedBall x R
    · exact hz_min hy
    · have hyR : R < ‖x - y‖ := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
        exact hy
      have hR_bound : τ * L 0 + τ * M + 1 ≤ R := le_max_right 0 _
      have hc := hopfLax_term_coercive hφ hτ hM x y
      have hzx : term z ≤ term x := hz_min hx_mem
      have htx : term x = τ * L 0 + φ x := by simp [term]
      change term z ≤ τ * L (τ⁻¹ • (x - y)) + φ y
      linarith
  refine ⟨z, le_antisymm (hopfLaxInf_le_term hL hs hφ hτ x z) (le_ciInf hmin_all)⟩

private theorem tendsto_ray_slope {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} {t ut : ℝ}
    (hdiff : HasFDerivAt u ((innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (x, t))
    (v : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * (u (x + h • v, t + h * τ) - u (x, t)))
      (𝓝[>] 0) (𝓝 (inner ℝ p v + ut * τ)) := by
  have hx : HasDerivAt (fun h : ℝ => x + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have ht : HasDerivAt (fun h : ℝ => t + h * τ) τ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const τ).const_add t
  have hγ : HasDerivAt (fun h : ℝ => (x + h • v, t + h * τ)) (v, τ) 0 := hx.prodMk ht
  have h0 : (x + (0 : ℝ) • v, t + (0 : ℝ) * τ) = (x, t) := by simp
  have hcomp : HasDerivAt (fun h : ℝ => u (x + h • v, t + h * τ))
      (((innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (v, τ)) 0 := by
    rw [← h0] at hdiff
    exact hdiff.comp_hasDerivAt 0 hγ
  have heval : ((innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (v, τ) =
      inner ℝ p v + ut * τ := by
    simp [ContinuousLinearMap.coprod_apply]
  rw [heval] at hcomp
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) self_notMem_Ioi).mp
    (hcomp.hasDerivWithinAt)
  have hfun : slope (fun h : ℝ => u (x + h • v, t + h * τ)) 0 =
      fun h : ℝ => h⁻¹ * (u (x + h • v, t + h * τ) - u (x, t)) := by
    ext h
    rw [slope_def_module, sub_zero, h0, smul_eq_mul]
  rwa [hfun] at hslope

/-- Lagrangian-form version of Evans §3.3.2, Theorem 5: for convex, superlinear `L` and Lipschitz
`g`, at any differentiability point `(x, t)` (`t > 0`) of `hopfLax L g`, the Fenchel–Legendre
conjugate of `L` at `p = Du(x, t)` equals `-u_t(x, t)`. -/
theorem hopfLax_hasFDerivAt_conjugate {L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
    (hL : ConvexOn ℝ univ L) (hs : Superlinear L) (hg : LipschitzWith K g)
    {x p : EuclideanSpace ℝ (Fin n)} {t ut : ℝ} (ht : 0 < t)
    (hdiff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ => hopfLax L g z.1 z.2)
      ((innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (x, t)) :
    conjugate (fun v => (L v : EReal)) (innerSL ℝ p) = ((-ut : ℝ) : EReal) := by
  have hG := Superlinear.exists_bound hL hs
  have hupper : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ p v - L v ≤ -ut := by
    intro v
    have hlim := tendsto_ray_slope hdiff v 1
    have hle : inner ℝ p v + ut * 1 ≤ L v := by
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      change 0 < h at hh
      have hth : 0 < t + h * 1 := by linarith
      have ht_lt : t < t + h * 1 := by linarith
      have hsemi := hopfLaxInf_semigroup hL hG hg ht ht_lt (x + h • v)
      have hsub : t + h * 1 - t = h := by ring
      rw [hsub] at hsemi
      have hφ_lip : LipschitzWith K (fun y => hopfLaxInf L g y t) :=
        lipschitzWith_hopfLaxInf hG hg ht
      have hbound := hopfLaxInf_le_term hL hs hφ_lip hh (x + h • v) x
      have hv_eq : h⁻¹ • (x + h • v - x) = v := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
      rw [hv_eq] at hbound
      have hu1 : hopfLax L g (x + h • v) (t + h * 1) = hopfLaxInf L g (x + h • v) (t + h * 1) :=
        hopfLax_of_pos hth (x + h • v)
      have hu0 : hopfLax L g x t = hopfLaxInf L g x t := hopfLax_of_pos ht x
      have hdiff_le : hopfLax L g (x + h • v) (t + h * 1) - hopfLax L g x t ≤ h * L v := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_le (inv_pos.mpr hh).le
      rwa [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at hmul
    linarith
  obtain ⟨z, hz⟩ := hopfLaxInf_attained hL hs hg ht x
  set q : EuclideanSpace ℝ (Fin n) := t⁻¹ • (x - z)
  have hlower : -ut ≤ inner ℝ p q - L q := by
    have hlim := tendsto_ray_slope hdiff (-q) (-1)
    have hle : inner ℝ p (-q) + ut * (-1) ≤ -L q := by
      refine le_of_tendsto hlim ?_
      have hmem : Ioo (0 : ℝ) t ∈ 𝓝[>] (0 : ℝ) := by
        rw [← Ioi_inter_Iio]
        exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht))
      filter_upwards [hmem] with h hh
      rcases hh with ⟨hh_pos, hh_lt⟩
      set s : ℝ := t + h * (-1)
      have hs_pos : 0 < s := by dsimp [s]; linarith
      set y : EuclideanSpace ℝ (Fin n) := x + h • (-q)
      have hyz : s⁻¹ • (y - z) = q := by
        have hsub : y - z = (s * t⁻¹) • (x - z) := by
          dsimp [y, q, s]
          rw [smul_neg, ← sub_eq_add_neg, smul_smul]
          have : x - (h * t⁻¹) • (x - z) - z =
              (1 : ℝ) • (x - z) - (h * t⁻¹) • (x - z) := by
            rw [one_smul]; abel
          rw [this, ← sub_smul]
          congr 1
          field_simp [ht.ne']
          ring
        rw [hsub, smul_smul]
        congr 1
        field_simp [hs_pos.ne', ht.ne']
      have hbound := hopfLaxInf_le_term hL hs hg hs_pos y z
      rw [hyz] at hbound
      have hus : hopfLax L g y s = hopfLaxInf L g y s := hopfLax_of_pos hs_pos y
      have hut_eq : hopfLax L g x t = t * L q + g z := (hopfLax_of_pos ht x).trans hz
      have hdiff_le : hopfLax L g y s - hopfLax L g x t ≤ -(h * L q) := by
        have hst : s - t = -h := by dsimp [s]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_le (inv_pos.mpr hh_pos).le
      have hrhs : h⁻¹ * -(h * L q) = -L q := by field_simp [hh_pos.ne']
      rwa [hrhs] at hmul
    simp only [inner_neg_right] at hle
    linarith
  have hq_eq : inner ℝ p q - L q = -ut := le_antisymm (hupper q) hlower
  have hmax : ∀ v, inner ℝ p v - L v ≤ inner ℝ p q - L q := fun v =>
    (hupper v).trans_eq hq_eq.symm
  rw [conjugate_eq_coe_of_maximizer hmax, hq_eq]

end AttainmentAndSlopes

/-- **Evans §3.3.2, Theorem 5 (Solving the Hamilton–Jacobi equation, p. 127).**
Let `H : ℝⁿ → ℝ` be convex and superlinear, let `L = H*` be its Legendre transform, and let
`g : ℝⁿ → ℝ` be `K`-Lipschitz. If `t > 0` and the Hopf–Lax function `u = hopfLax L g` is Fréchet
differentiable at `(x, t)` with spatial gradient `p = Du(x, t)` and time derivative
`ut = u_t(x, t)`, then `ut + H p = 0`.

Compared with the book's prose: smoothness of `H` (mentioned heuristically on p. 123 from §3.3.1)
is omitted because the proof uses only convexity and superlinearity; `L = H*` is written as
`q ↦ (conjugate (fun w => (H w : EReal)) (innerSL ℝ q)).toReal`, which is finite everywhere by
`conjugate_coe_toReal_of_superlinear`; and differentiability at `(x, t)` is stated with
`HasFDerivAt` and `(innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)` so no bare `fderiv`
appears. -/
theorem hopfLax_solves_hamiltonJacobi {n : ℕ}
    {H g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
    (hH : ConvexOn ℝ univ H) (hs : Superlinear H) (hg : LipschitzWith K g)
    {x p : EuclideanSpace ℝ (Fin n)} {t ut : ℝ} (ht : 0 < t)
    (hdiff : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
        hopfLax (fun q => (conjugate (fun w => (H w : EReal)) (innerSL ℝ q)).toReal) g z.1 z.2)
      ((innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (x, t)) :
    ut + H p = 0 := by
  let L : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q => (conjugate (fun w => (H w : EReal)) (innerSL ℝ q)).toReal
  have hL_conv : ConvexOn ℝ univ L := convexOn_conjugate_of_superlinear hH hs
  have hL_sup : Superlinear L := superlinear_conjugate hH hs
  have hconj := hopfLax_hasFDerivAt_conjugate hL_conv hL_sup hg ht hdiff
  have hbiconj : conjugate (fun v => (L v : EReal)) (innerSL ℝ p) = (H p : EReal) :=
    biconjugate_eq_of_superlinear hH hs p
  have heq : -ut = H p := EReal.coe_eq_coe_iff.mp (hconj.symm.trans hbiconj)
  linarith

/-- **Evans §3.3.2, Theorem 6 (Hopf–Lax formula as solution, p. 128).**
Let `H : ℝⁿ → ℝ` be convex and superlinear, let `L = H*` be its Legendre transform, and let
`g : ℝⁿ → ℝ` be `K`-Lipschitz. Then `u = hopfLax L g` is Lipschitz continuous on `ℝⁿ × [0, ∞)`,
is Fréchet differentiable and satisfies `u_t + H(Du) = 0` at Lebesgue-almost-every `(x, t)` with
`t > 0` (by Rademacher's theorem and `hopfLax_solves_hamiltonJacobi`), and satisfies
`u(x, 0) = g(x)` for all `x ∈ ℝⁿ`.

Compared with the book's prose: Lipschitz continuity is stated on `{z | 0 ≤ z.2}` (`ℝⁿ × [0, ∞)`),
matching Lemma 2 (`hopfLax_lipschitzOn`); almost-everywhere differentiability and `u_t + H(Du) = 0`
on `ℝⁿ × (0, ∞)` are combined via `HasFDerivAt` so no bare `fderiv` appears; and smoothness of `H`
is omitted. -/
theorem hopfLax_ae_solution {n : ℕ}
    {H g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
    (hH : ConvexOn ℝ univ H) (hs : Superlinear H) (hg : LipschitzWith K g) :
    let L : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun q => (conjugate (fun w => (H w : EReal)) (innerSL ℝ q)).toReal
    (∃ C : NNReal, LipschitzOnWith C
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ => hopfLax L g z.1 z.2) {z | 0 ≤ z.2}) ∧
    (∀ᵐ z : EuclideanSpace ℝ (Fin n) × ℝ ∂volume, 0 < z.2 →
      ∃ (p : EuclideanSpace ℝ (Fin n)) (ut : ℝ),
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × ℝ => hopfLax L g y.1 y.2)
          ((innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) z ∧
        ut + H p = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), hopfLax L g x 0 = g x) := by
  intro L
  have hL_conv : ConvexOn ℝ univ L := convexOn_conjugate_of_superlinear hH hs
  have hL_sup : Superlinear L := superlinear_conjugate hH hs
  have hG := Superlinear.exists_bound hL_conv hL_sup
  obtain ⟨C, hC0, hC⟩ := exists_const hG K
  have hlip : LipschitzOnWith (K + C.toNNReal)
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ => hopfLax L g z.1 z.2) {z | 0 ≤ z.2} :=
    hopfLax_lipschitzOn hL_conv hG hg hC0 hC
  refine ⟨⟨K + C.toNNReal, hlip⟩, ?_, fun x => hopfLax_zero L g x⟩
  have : Measure.IsAddHaarMeasure (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  filter_upwards [hlip.ae_differentiableWithinAt_of_mem (μ := volume)] with z hz hz_pos
  have hnhds : {y : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ y.2} ∈ 𝓝 z :=
    continuous_snd.continuousAt (Ici_mem_nhds hz_pos)
  have hdiffAt : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin n) × ℝ => hopfLax L g y.1 y.2) z :=
    (hz hz_pos.le).differentiableAt hnhds
  let f' := fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) × ℝ => hopfLax L g y.1 y.2) z
  let p : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (f'.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
  let ut : ℝ := f' (0, 1)
  have hf'_eq : f' = (innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ) := by
    refine ContinuousLinearMap.ext fun ⟨v, τ⟩ => ?_
    have hsplit : ((v, τ) : EuclideanSpace ℝ (Fin n) × ℝ) = (v, 0) + τ • (0, 1) := by
      ext <;> simp
    have hp_apply : inner ℝ p v = f' (v, 0) := by
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p) v = f' (v, 0)
      simp [p]
    calc
      f' (v, τ) = f' ((v, 0) + τ • (0, 1)) := congrArg f' hsplit
      _ = f' (v, 0) + τ * ut := by rw [f'.map_add, f'.map_smul, smul_eq_mul]
      _ = inner ℝ p v + ut * τ := by rw [hp_apply]; ring
      _ = ((innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (v, τ) := by
        simp [ContinuousLinearMap.coprod_apply]
  have hhas : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × ℝ => hopfLax L g y.1 y.2)
      ((innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) z := by
    simpa only [← hf'_eq] using hdiffAt.hasFDerivAt
  refine ⟨p, ut, hhas, ?_⟩
  rcases z with ⟨x, t⟩
  exact hopfLax_solves_hamiltonJacobi hH hs hg hz_pos hhas

end PDEBase.HamiltonJacobi
