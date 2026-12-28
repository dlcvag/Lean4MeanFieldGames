/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.TorusCalderonZygmund
import AnalysisBase.Sobolev.TorusMollifier

/-! # Global `W^{2,p}` regularity upgrade on the torus

This module upgrades distributional solutions of second-order elliptic equations on
`UnitAddTorus (Fin d)` to `AnalysisBase.Sobolev.TorusW2p.W2p d p`, for every exponent `1 < p < ∞`
and every dimension `d : ℕ` (`d = 0` included).

* `torus_w2p_norm_le_laplacian`: `‖w‖_{W^{2,p}} ≤ C (‖Δw‖_{L^p} + ‖w‖_{L^p})`.
* `torus_exists_w2p_of_hasWeakLaplacian`: if `u, g ∈ L^p(𝕋ᵈ)` satisfy `HasWeakLaplacian u g`
  (`∫ u Δφ = ∫ g φ`), then `u ∈ W^{2,p}(𝕋ᵈ)` with `Δu = g` and `‖u‖_{W^{2,p}} ≤ C (‖g‖ + ‖u‖)`.
  The proof uses closedness of the range of `w ↦ (Δw, w)` via `AntilipschitzWith` and
  approximation by canonical smooth periodic mollifiers.
* `torus_exists_w2p_of_weak_elliptic` and `torus_exists_w2p_of_weak_elliptic_of_continuous`:
  variable-coefficient regularity upgrade for `a(x) Δu + b(x) · ∇u + c(x) u = f` with
  `a ≥ λ > 0` a.e. (or `a` continuous and positive), `‖b‖ ≤ M_b` a.e., and `|c| ≤ M_c` a.e.,
  using the divided-by-`a` weak formulation `HasWeakLaplacian u ((f - b · ∇u - c u) / a)` with
  `u ∈ W^{1,p}(𝕋ᵈ)`.
* `torus_hasWeakLaplacian_of_elliptic_ae`: consistency of that weak formulation with a.e. `W^{2,p}`
  solutions (valid for all `1 ≤ p ≤ ∞` and `a ≠ 0` a.e.).
* `torus_exists_w2p_of_weak_elliptic_no_drift`: when `b = 0`, `u ∈ L^p(𝕋ᵈ)` suffices without
  requiring `u ∈ W^{1,p}(𝕋ᵈ)`.

The exponent restriction `1 < p < ∞` is genuinely required by the Calderón–Zygmund estimate, which
fails at the endpoints `p = 1` and `p = ∞`.

Sources:
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*
  (`GilTru`), §9.4–9.5: Theorem 9.9, Theorem 9.11, and Lemma 9.16 (per `TASK.md`, to be checked).
* L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`),
  Chapter 6. -/

open MeasureTheory Filter Set Topology
open AnalysisBase.Domains AnalysisBase.Sobolev
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal SchwartzMap

noncomputable section

namespace PDEBase.Elliptic

private lemma laplacian_ofSmooth_smoothConvolution_of_hasWeakLaplacian
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ρ : SmoothPeriodic d)
    {u g : Lp ℝ p (torusMeasure d)} (hw : TorusW2p.HasWeakLaplacian u g) :
    TorusW2p.laplacian (TorusW2p.ofSmooth p (TorusDensity.smoothConvolution ρ u)) =
      TorusMollifier.smoothConvolutionLp p ρ g := by
  apply Lp.ext
  have h1 := TorusW2p.laplacian_ofSmooth p (TorusDensity.smoothConvolution ρ u)
  have h2 := TorusMollifier.smoothConvolutionLp_ae p ρ g
  filter_upwards [h1, h2] with z hz1 hz2
  obtain ⟨x, rfl⟩ := (TorusDensity.torusQuotient_isOpenQuotientMap d).surjective z
  rw [hz1, hz2, TorusW2p.smoothLaplacianToTorus, SmoothPeriodic.toTorus_lift,
    SmoothPeriodic.toTorus_lift]
  exact TorusMollifier.smoothLaplacian_smoothConvolution_of_hasWeakLaplacian ρ hw x

/-- **Result 1: The `W^{2,p}(𝕋ᵈ)` norm is controlled by the Laplacian and `L^p` norm**
(specialization of `torus_w2p_elliptic_estimate`, Gilbarg–Trudinger `GilTru`, Theorem 9.11, per
`TASK.md`, to be checked). Holds for every `d : ℕ` (`d = 0` included) and every `1 < p < ∞`; the
condition `1 < p < ∞` is genuinely needed because the Calderón–Zygmund estimate fails for `p = 1`
and `p = ∞`. -/
theorem torus_w2p_norm_le_laplacian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : TorusW2p.W2p d p,
      ‖w‖ ≤ C * (‖TorusW2p.laplacian w‖ + ‖TorusW2p.value w‖) := by
  obtain ⟨C, hC0, hC⟩ :=
    torus_w2p_elliptic_estimate (d := d) (p := p) hp hp_top zero_lt_one le_rfl le_rfl
  refine ⟨C, hC0, fun w => ?_⟩
  refine hC (a := fun _ => (1 : ℝ)) (b := fun _ => (0 : EuclideanSpace ℝ (Fin d)))
    (c := fun _ => (0 : ℝ))
    (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ => by simp only [norm_zero, le_rfl])
    (Eventually.of_forall fun _ => by simp only [abs_zero, le_rfl])
    w (TorusW2p.laplacian w)
    (Eventually.of_forall fun x => by
      simp only [one_mul, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero])

private lemma isClosed_range_prod_of_bound {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (f₁ : E →L[ℝ] F₁) (f₂ : E →L[ℝ] F₂) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ w : E, ‖w‖ ≤ C * (‖f₁ w‖ + ‖f₂ w‖)) :
    IsClosed (Set.range (f₁.prod f₂)) := by
  let K : ℝ≥0 := ⟨2 * C, mul_nonneg zero_le_two hC0⟩
  have hK : ∀ w : E, ‖w‖ ≤ (K : ℝ) * ‖(f₁.prod f₂) w‖ := fun w => by
    have hnorm : ‖(f₁.prod f₂) w‖ = max ‖f₁ w‖ ‖f₂ w‖ := Prod.norm_def (f₁ w, f₂ w)
    have hsum : ‖f₁ w‖ + ‖f₂ w‖ ≤ 2 * ‖(f₁.prod f₂) w‖ := by
      rw [hnorm]
      linarith [le_max_left ‖f₁ w‖ ‖f₂ w‖, le_max_right ‖f₁ w‖ ‖f₂ w‖]
    calc ‖w‖ ≤ C * (‖f₁ w‖ + ‖f₂ w‖) := hC w
      _ ≤ C * (2 * ‖(f₁.prod f₂) w‖) := mul_le_mul_of_nonneg_left hsum hC0
      _ = (K : ℝ) * ‖(f₁.prod f₂) w‖ := by change _ = (2 * C) * ‖(f₁.prod f₂) w‖; ring
  exact ((f₁.prod f₂).antilipschitz_of_bound hK).isClosed_range (f₁.prod f₂).uniformContinuous

/-- **Result 2: Constant-coefficient `W^{2,p}(𝕋ᵈ)` regularity upgrade** (project torus analogue of
Gilbarg–Trudinger `GilTru`, §9.4–9.5, Theorem 9.9 / Theorem 9.11 / Lemma 9.16, per `TASK.md`, to be
checked). If `u, g ∈ L^p(𝕋ᵈ)` satisfy `HasWeakLaplacian u g` (`∫ u Δφ = ∫ g φ`), then `u`
belongs to `TorusW2p.W2p d p` (`TorusW2p.value w = u`), with `TorusW2p.laplacian w = g` and
`‖w‖ ≤ C * (‖g‖ + ‖u‖)` where `C` depends only on `d` and `p`. The witness `w` is unique by
`TorusW2p.value_injective`. Holds for every `d : ℕ` (`d = 0` included) and `1 < p < ∞`, which is
genuinely required since Calderón–Zygmund regularity fails for `p = 1` and `p = ∞`. -/
theorem torus_exists_w2p_of_hasWeakLaplacian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u g : Lp ℝ p (torusMeasure d)),
      TorusW2p.HasWeakLaplacian u g →
        ∃ w : TorusW2p.W2p d p, TorusW2p.value w = u ∧ TorusW2p.laplacian w = g ∧
          ‖w‖ ≤ C * (‖g‖ + ‖u‖) := by
  obtain ⟨C, hC0, hC⟩ := torus_w2p_norm_le_laplacian (d := d) (p := p) hp hp_top
  let f₁ : TorusW2p.W2p d p →L[ℝ] Lp ℝ p (torusMeasure d) := TorusW2p.laplacian (d := d) (p := p)
  let f₂ : TorusW2p.W2p d p →L[ℝ] Lp ℝ p (torusMeasure d) := TorusW2p.value (d := d) (p := p)
  let T : TorusW2p.W2p d p →L[ℝ] Lp ℝ p (torusMeasure d) × Lp ℝ p (torusMeasure d) := f₁.prod f₂
  have hClosed : IsClosed (Set.range T) :=
    isClosed_range_prod_of_bound (E := TorusW2p.W2p d p)
      (F₁ := Lp ℝ p (torusMeasure d)) (F₂ := Lp ℝ p (torusMeasure d)) f₁ f₂ hC0 hC
  refine ⟨C, hC0, fun u g hw => ?_⟩
  let wSeq : ℝ → TorusW2p.W2p d p := fun ε =>
    TorusW2p.ofSmooth p (TorusDensity.smoothConvolution (TorusMollifier.torusMollifier d ε) u)
  have hT_eq : ∀ ε : ℝ, T (wSeq ε) =
      (TorusMollifier.smoothConvolutionLp p (TorusMollifier.torusMollifier d ε) g,
        TorusMollifier.smoothConvolutionLp p (TorusMollifier.torusMollifier d ε) u) := fun ε =>
    (ContinuousLinearMap.prod_apply f₁ f₂ (wSeq ε)).trans <|
      Prod.ext
        (laplacian_ofSmooth_smoothConvolution_of_hasWeakLaplacian
          (TorusMollifier.torusMollifier d ε) hw)
        (TorusMollifier.smoothConvolutionLp_eq_value_ofSmooth_w2p p
          (TorusMollifier.torusMollifier d ε) u).symm
  have hTend : Tendsto (fun ε => T (wSeq ε)) (𝓝[>] (0 : ℝ)) (𝓝 (g, u)) := by
    simp_rw [hT_eq]
    exact (TorusMollifier.tendsto_mollify_Lp hp_top g).prodMk_nhds
      (TorusMollifier.tendsto_mollify_Lp hp_top u)
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hmem_clos : (g, u) ∈ closure (Set.range T) :=
    mem_closure_of_tendsto hTend (Eventually.of_forall fun ε => ⟨wSeq ε, rfl⟩)
  rw [hClosed.closure_eq] at hmem_clos
  obtain ⟨w, hwT⟩ := hmem_clos
  have hwT' : (f₁ w, f₂ w) = (g, u) :=
    (ContinuousLinearMap.prod_apply f₁ f₂ w).symm.trans hwT
  rcases Prod.ext_iff.mp hwT' with ⟨hlap, hval⟩
  have hw_est : ‖w‖ ≤ C * (‖g‖ + ‖u‖) :=
    (hC w).trans_eq (congrArg₂ (fun a b => C * (‖a‖ + ‖b‖)) hlap hval)
  exact ⟨w, hval, hlap, hw_est⟩

private lemma exists_w2p_of_hasWeakLaplacian_elliptic_aux {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {a : UnitAddTorus (Fin d) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ᵐ x ∂torusMeasure d, lam ≤ a x)
    {u : Lp ℝ p (torusMeasure d)} {num domNum : UnitAddTorus (Fin d) → ℝ}
    (hdomNum : MemLp domNum p (torusMeasure d))
    (hnum_le : ∀ᵐ x ∂torusMeasure d, ‖num x‖ ≤ ‖domNum x‖)
    (hw : TorusW2p.HasWeakLaplacian u (fun x => num x / a x)) :
    ∃ w : TorusW2p.W2p d p,
      TorusW2p.value w = u ∧
      (∀ᵐ x ∂torusMeasure d, a x * TorusW2p.laplacian w x = num x) := by
  obtain ⟨_, _, hUpg⟩ := torus_exists_w2p_of_hasWeakLaplacian (d := d) (p := p) hp hp_top
  have hle : ∀ᵐ x ∂torusMeasure d, ‖num x / a x‖ ≤ lam⁻¹ * ‖domNum x‖ := by
    filter_upwards [ha, hnum_le] with x hax hnx
    have hax_pos : 0 < a x := lt_of_lt_of_le hlam hax
    calc ‖num x / a x‖ = (a x)⁻¹ * ‖num x‖ := by
          rw [norm_div, Real.norm_eq_abs (a x), abs_of_pos hax_pos, div_eq_inv_mul, mul_comm]
      _ ≤ lam⁻¹ * ‖domNum x‖ :=
          mul_le_mul (inv_anti₀ hlam hax) hnx (norm_nonneg _) (inv_nonneg.mpr hlam.le)
  have hh_mem : MemLp (fun x => num x / a x) p (torusMeasure d) :=
    hdomNum.of_le_mul hw.2.1.aestronglyMeasurable hle
  have hwLp : TorusW2p.HasWeakLaplacian u (hh_mem.toLp (fun x => num x / a x)) :=
    (TorusW2p.hasWeakLaplacian_congr (ae_eq_refl _) (MemLp.coeFn_toLp hh_mem).symm).mp hw
  obtain ⟨w, hw_val, hw_lap, -⟩ := hUpg u (hh_mem.toLp (fun x => num x / a x)) hwLp
  have hlap_ae : (TorusW2p.laplacian w : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun x => num x / a x := by
    filter_upwards [MemLp.coeFn_toLp hh_mem] with x hx
    rw [hw_lap, hx]
  have hpde : ∀ᵐ x ∂torusMeasure d, a x * TorusW2p.laplacian w x = num x := by
    filter_upwards [ha, hlap_ae] with x hax hlapx
    rw [hlapx, mul_div_cancel₀ _ (lt_of_lt_of_le hlam hax).ne']
  exact ⟨w, hw_val, hpde⟩

private lemma weak_elliptic_dom_memLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Mb Mc : ℝ) (u : Torus.W1p d p) (f : Lp ℝ p (torusMeasure d)) :
    MemLp
      (fun x => ‖f x‖ + Mb * (∑ i : Fin d, ‖Torus.gradient i u x‖) + Mc * ‖Torus.value u x‖)
      p (torusMeasure d) := by
  have hf_m : MemLp (fun x => ‖f x‖) p (torusMeasure d) := (Lp.memLp f).norm
  have hg_m : MemLp (fun x => ∑ i : Fin d, ‖Torus.gradient i u x‖) p (torusMeasure d) :=
    memLp_finsetSum Finset.univ fun i _ => (Lp.memLp (Torus.gradient i u)).norm
  have hv_m : MemLp (fun x => ‖Torus.value u x‖) p (torusMeasure d) :=
    (Lp.memLp (Torus.value u)).norm
  exact (hf_m.add (hg_m.const_smul Mb)).add (hv_m.const_smul Mc)

private lemma weak_elliptic_num_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Mb Mc : ℝ} {b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : UnitAddTorus (Fin d) → ℝ}
    (hb : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ Mb)
    (hc : ∀ᵐ x ∂torusMeasure d, |c x| ≤ Mc)
    (u : Torus.W1p d p) (f : Lp ℝ p (torusMeasure d)) :
    ∀ᵐ x ∂torusMeasure d,
      ‖f x - (∑ i : Fin d, b x i * Torus.gradient i u x) - c x * Torus.value u x‖ ≤
        ‖‖f x‖ + Mb * (∑ i : Fin d, ‖Torus.gradient i u x‖) + Mc * ‖Torus.value u x‖‖ := by
  filter_upwards [hb, hc] with x hbx hcx
  refine le_trans ?_ ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
  refine (norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (Finset.mul_sum _ _ _).symm
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (b x) i).trans hbx) (norm_nonneg _)
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hcx (norm_nonneg _)

private lemma weak_elliptic_pde_ae {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : UnitAddTorus (Fin d) → ℝ}
    {b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : UnitAddTorus (Fin d) → ℝ}
    {u : Torus.W1p d p} {f : Lp ℝ p (torusMeasure d)} {w : TorusW2p.W2p d p}
    (hw_w1p : TorusW2p.toW1p w = u)
    (hlap_num : ∀ᵐ x ∂torusMeasure d,
      a x * TorusW2p.laplacian w x =
        f x - (∑ i : Fin d, b x i * Torus.gradient i u x) - c x * Torus.value u x) :
    ∀ᵐ x ∂torusMeasure d,
      a x * TorusW2p.laplacian w x +
        (∑ i : Fin d, b x i * TorusW2p.gradient i w x) +
        c x * TorusW2p.value w x = f x := by
  have hw_val : TorusW2p.value w = Torus.value u := congrArg Torus.value hw_w1p
  have hw_grad : ∀ i : Fin d, TorusW2p.gradient i w = Torus.gradient i u := fun i =>
    congrArg (Torus.gradient i) hw_w1p
  filter_upwards [hlap_num] with x hpx
  have hsum_eq : (∑ i : Fin d, b x i * TorusW2p.gradient i w x) =
      ∑ i : Fin d, b x i * Torus.gradient i u x :=
    Finset.sum_congr rfl fun i _ =>
      congrArg (fun g : Lp ℝ p (torusMeasure d) => b x i * g x) (hw_grad i)
  have hval_eq : c x * TorusW2p.value w x = c x * Torus.value u x :=
    congrArg (fun v : Lp ℝ p (torusMeasure d) => c x * v x) hw_val
  calc a x * TorusW2p.laplacian w x +
        (∑ i : Fin d, b x i * TorusW2p.gradient i w x) +
        c x * TorusW2p.value w x
      = (f x - (∑ i : Fin d, b x i * Torus.gradient i u x) - c x * Torus.value u x) +
        (∑ i : Fin d, b x i * Torus.gradient i u x) + c x * Torus.value u x :=
        congrArg₂ (· + ·) (congrArg₂ (· + ·) hpx hsum_eq) hval_eq
    _ = f x := by ring

/-- **Result 3: Variable-coefficient `W^{2,p}(𝕋ᵈ)` regularity upgrade** (project torus analogue of
Gilbarg–Trudinger `GilTru`, §9.4–9.5, Theorem 9.11 / Lemma 9.16, per `TASK.md`, to be checked).

For `a ≥ λ > 0` a.e., `‖b‖ ≤ M_b` a.e., and `|c| ≤ M_c` a.e., a mere `a(x) Δu` makes no sense as
a distribution when `a` is only continuous or measurable. Instead we use the divided-by-`a` weak
formulation `HasWeakLaplacian (Torus.value u) ((f - b · ∇u - c u) / a)` with `u ∈ W^{1,p}(𝕋ᵈ)`
(and no measurability or continuity assumption on `a`, `b`, `c`: `HasWeakLaplacian` carries
integrability of the quotient). Because `b · ∇u` requires `∇u` as a function, `u ∈ W^{1,p}(𝕋ᵈ)`
is genuinely needed when `b ≠ 0`. The resulting `w : TorusW2p.W2p d p` is unique by
`TorusW2p.toW1p_injective`, satisfies `a Δw + b · ∇w + c w = f` a.e., and obeys
`‖w‖ ≤ C * (‖f‖ + ‖Torus.value u‖)` with `C` depending only on `d`, `p`, `λ`, `M_b`, `M_c`. Holds
for every `d : ℕ` (`d = 0` included) and `1 < p < ∞` (genuinely required; fails at `p = 1, ∞`). -/
theorem torus_exists_w2p_of_weak_elliptic {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {lam Mb Mc : ℝ} (hlam : 0 < lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : UnitAddTorus (Fin d) → ℝ}
        {b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
        {c : UnitAddTorus (Fin d) → ℝ},
        (∀ᵐ x ∂torusMeasure d, lam ≤ a x) →
        (∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ Mb) →
        (∀ᵐ x ∂torusMeasure d, |c x| ≤ Mc) →
        ∀ (u : Torus.W1p d p) (f : Lp ℝ p (torusMeasure d)),
          TorusW2p.HasWeakLaplacian (Torus.value u)
            (fun x => (f x - (∑ i : Fin d, b x i * Torus.gradient i u x) -
              c x * Torus.value u x) / a x) →
          ∃ w : TorusW2p.W2p d p,
            TorusW2p.toW1p w = u ∧
            (∀ᵐ x ∂torusMeasure d,
              a x * TorusW2p.laplacian w x +
                (∑ i : Fin d, b x i * TorusW2p.gradient i w x) +
                c x * TorusW2p.value w x = f x) ∧
            ‖w‖ ≤ C * (‖f‖ + ‖Torus.value u‖) := by
  obtain ⟨C, hC0, hC⟩ := torus_w2p_elliptic_estimate (d := d) (p := p) hp hp_top hlam hMb hMc
  refine ⟨C, hC0, fun {a b c} ha hb hc u f hw => ?_⟩
  obtain ⟨w, hw_val, hlap_num⟩ := exists_w2p_of_hasWeakLaplacian_elliptic_aux
    (d := d) (p := p) hp hp_top hlam ha
    (weak_elliptic_dom_memLp Mb Mc u f) (weak_elliptic_num_le hb hc u f) hw
  have hw_w1p : TorusW2p.toW1p w = u := Torus.value_injective hw_val
  have hpde := weak_elliptic_pde_ae hw_w1p hlap_num
  have hnorm_w : ‖w‖ ≤ C * (‖f‖ + ‖Torus.value u‖) :=
    (hC ha hb hc w f hpde).trans_eq (congrArg (fun v => C * (‖f‖ + ‖v‖)) hw_val)
  exact ⟨w, hw_w1p, hpde, hnorm_w⟩

/-- **Consistency of the divided-by-`a` weak formulation**: every `w : TorusW2p.W2p d p`
satisfying `a Δw + b · ∇w + c w = f` a.e. with `a ≠ 0` a.e. satisfies the `HasWeakLaplacian`
hypothesis of `torus_exists_w2p_of_weak_elliptic`. Holds for every `1 ≤ p ≤ ∞`, every `d : ℕ`,
and any `f : UnitAddTorus (Fin d) → ℝ` (no `L^p` integrability or ellipticity lower bound is
needed for this direction). -/
theorem torus_hasWeakLaplacian_of_elliptic_ae {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : UnitAddTorus (Fin d) → ℝ}
    {b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : UnitAddTorus (Fin d) → ℝ}
    (ha : ∀ᵐ x ∂torusMeasure d, a x ≠ 0)
    {w : TorusW2p.W2p d p} {f : UnitAddTorus (Fin d) → ℝ}
    (hpde : ∀ᵐ x ∂torusMeasure d,
      a x * TorusW2p.laplacian w x +
        (∑ i : Fin d, b x i * TorusW2p.gradient i w x) +
        c x * TorusW2p.value w x = f x) :
    TorusW2p.HasWeakLaplacian (Torus.value (TorusW2p.toW1p w))
      (fun x => (f x - (∑ i : Fin d, b x i * Torus.gradient i (TorusW2p.toW1p w) x) -
        c x * Torus.value (TorusW2p.toW1p w) x) / a x) := by
  have hlap_ae : (TorusW2p.laplacian w : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun x => (f x - (∑ i : Fin d, b x i * Torus.gradient i (TorusW2p.toW1p w) x) -
        c x * Torus.value (TorusW2p.toW1p w) x) / a x := by
    filter_upwards [ha, hpde] with x hax hpx
    have h1 : Torus.value (TorusW2p.toW1p w) x = TorusW2p.value w x := rfl
    have h2 : ∀ i, Torus.gradient i (TorusW2p.toW1p w) x = TorusW2p.gradient i w x := fun _ => rfl
    simp only [h1, h2]
    rw [eq_div_iff hax]
    linarith
  exact (TorusW2p.hasWeakLaplacian_congr (ae_eq_refl _) hlap_ae).mp (TorusW2p.hasWeakLaplacian w)

/-- **Result 4: Variable-coefficient `W^{2,p}(𝕋ᵈ)` regularity upgrade for continuous positive
leading coefficient `a`** (corollary of `torus_exists_w2p_of_weak_elliptic` with
`λ = min_{𝕋ᵈ} a > 0`, Gilbarg–Trudinger `GilTru`, §9.4–9.5, Theorem 9.11 / Lemma 9.16, per
`TASK.md`, to be checked). Holds for every `d : ℕ` (`d = 0` included) and `1 < p < ∞` (genuinely
required; fails at `p = 1, ∞`), with `u ∈ W^{1,p}(𝕋ᵈ)` genuinely required when `b ≠ 0`. -/
theorem torus_exists_w2p_of_weak_elliptic_of_continuous {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {a : UnitAddTorus (Fin d) → ℝ} (ha_cont : Continuous a) (ha_pos : ∀ x, 0 < a x)
    {Mb Mc : ℝ} (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
        {c : UnitAddTorus (Fin d) → ℝ},
        (∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ Mb) →
        (∀ᵐ x ∂torusMeasure d, |c x| ≤ Mc) →
        ∀ (u : Torus.W1p d p) (f : Lp ℝ p (torusMeasure d)),
          TorusW2p.HasWeakLaplacian (Torus.value u)
            (fun x => (f x - (∑ i : Fin d, b x i * Torus.gradient i u x) -
              c x * Torus.value u x) / a x) →
          ∃ w : TorusW2p.W2p d p,
            TorusW2p.toW1p w = u ∧
            (∀ᵐ x ∂torusMeasure d,
              a x * TorusW2p.laplacian w x +
                (∑ i : Fin d, b x i * TorusW2p.gradient i w x) +
                c x * TorusW2p.value w x = f x) ∧
            ‖w‖ ≤ C * (‖f‖ + ‖Torus.value u‖) := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty ha_cont.continuousOn
  obtain ⟨C, hC0, hC⟩ :=
    torus_exists_w2p_of_weak_elliptic (d := d) (p := p) hp hp_top (ha_pos x₀) hMb hMc
  exact ⟨C, hC0, fun hb hc u f hw =>
    hC (Eventually.of_forall fun x => hx₀ (mem_univ x)) hb hc u f hw⟩

/-- **Result 5: Drift-free variable-coefficient `W^{2,p}(𝕋ᵈ)` regularity upgrade from `L^p`**
(project torus analogue of Gilbarg–Trudinger `GilTru`, §9.4–9.5, Lemma 9.16, per `TASK.md`, to be
checked). When `b = 0`, no first-order derivative is present, so `u ∈ L^p(𝕋ᵈ)` suffices in place
of `u ∈ W^{1,p}(𝕋ᵈ)`. Holds for every `d : ℕ` (`d = 0` included) and `1 < p < ∞` (genuinely
required; fails at `p = 1, ∞`). -/
theorem torus_exists_w2p_of_weak_elliptic_no_drift {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {lam Mc : ℝ} (hlam : 0 < lam) (hMc : 0 ≤ Mc) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a c : UnitAddTorus (Fin d) → ℝ},
        (∀ᵐ x ∂torusMeasure d, lam ≤ a x) →
        (∀ᵐ x ∂torusMeasure d, |c x| ≤ Mc) →
        ∀ (u f : Lp ℝ p (torusMeasure d)),
          TorusW2p.HasWeakLaplacian u (fun x => (f x - c x * u x) / a x) →
          ∃ w : TorusW2p.W2p d p,
            TorusW2p.value w = u ∧
            (∀ᵐ x ∂torusMeasure d,
              a x * TorusW2p.laplacian w x + c x * TorusW2p.value w x = f x) ∧
            ‖w‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨C, hC0, hC⟩ :=
    torus_w2p_elliptic_estimate (d := d) (p := p) hp hp_top hlam le_rfl hMc
  refine ⟨C, hC0, fun {a c} ha hc u f hw => ?_⟩
  have hdomNum : MemLp (fun x => ‖f x‖ + Mc * ‖u x‖) p (torusMeasure d) :=
    (Lp.memLp f).norm.add ((Lp.memLp u).norm.const_smul Mc)
  have hnum_le : ∀ᵐ x ∂torusMeasure d, ‖f x - c x * u x‖ ≤ ‖‖f x‖ + Mc * ‖u x‖‖ := by
    filter_upwards [hc] with x hcx
    refine le_trans ?_ ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hcx (norm_nonneg _)
  obtain ⟨w, hw_val, hlap_num⟩ := exists_w2p_of_hasWeakLaplacian_elliptic_aux
    (d := d) (p := p) hp hp_top hlam ha hdomNum hnum_le hw
  have hpde : ∀ᵐ x ∂torusMeasure d,
      a x * TorusW2p.laplacian w x + c x * TorusW2p.value w x = f x := by
    filter_upwards [hlap_num] with x hpx
    rw [hpx, hw_val]
    ring
  have hpde0 : ∀ᵐ x ∂torusMeasure d,
      a x * TorusW2p.laplacian w x +
        (∑ i : Fin d, (0 : EuclideanSpace ℝ (Fin d)) i * TorusW2p.gradient i w x) +
        c x * TorusW2p.value w x = f x := by
    filter_upwards [hpde] with x hpx
    simpa only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using hpx
  have hnorm_w := hC (b := fun _ => (0 : EuclideanSpace ℝ (Fin d)))
    ha (Eventually.of_forall fun _ => by simp only [norm_zero, le_rfl]) hc w f hpde0
  rw [hw_val] at hnorm_w
  exact ⟨w, hw_val, hpde, hnorm_w⟩

end PDEBase.Elliptic

end
