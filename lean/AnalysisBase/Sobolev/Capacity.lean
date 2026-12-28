/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CapacitySpace

/-!
# Sobolev $p$-Capacity on $\mathbb{R}^n$

This file defines the $p$-capacity of subsets of $\mathbb{R}^n$ for $1 \le p < n$ and proves its
basic measure-theoretic and geometric properties following Evans and Gariepy, *Measure Theory and
Fine Properties of Functions*, revised edition (`evansgariepy2015`), Section 4.7.1:

- `AnalysisBase.Sobolev.pCapacity` (Definition 4.10, printed p. 171):
  $\operatorname{Cap}_p(A) := \inf \{\int_{\mathbb{R}^n} |Df|^p \, dx \mid f \in K^p,\;
  A \subseteq \{f \ge 1\}^\circ\}$.
- `AnalysisBase.Sobolev.pCapacity_empty`, `AnalysisBase.Sobolev.pCapacity_mono`,
  `AnalysisBase.Sobolev.pCapacity_iUnion_le`, and `AnalysisBase.Sobolev.pCapacityOuterMeasure`
  (Theorem 4.14, printed p. 174): $\operatorname{Cap}_p$ is an outer measure on $\mathbb{R}^n$.
- `AnalysisBase.Sobolev.pCapacity_eq_iInf_isOpen` (Theorem 4.15(i), printed p. 175): outer
  regularity by open sets.
- `AnalysisBase.Sobolev.pCapacity_smul` (Theorem 4.15(ii), printed p. 175): scaling
  $\operatorname{Cap}_p(\lambda A) = \lambda^{n-p} \operatorname{Cap}_p(A)$ for $\lambda > 0$.
- `AnalysisBase.Sobolev.pCapacity_affineIsometry` and `AnalysisBase.Sobolev.pCapacity_vadd`
  (Theorem 4.15(iii), printed p. 175): invariance under affine isometries (and translations).
- `AnalysisBase.Sobolev.pCapacity_ball` and `AnalysisBase.Sobolev.pCapacity_closedBall`
  (Theorem 4.15(iv), printed p. 175): capacity of balls.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function
open scoped ENNReal NNReal ContDiff Topology Pointwise

namespace AnalysisBase.Sobolev

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Definition of $p$-capacity (Definition 4.10) -/

/-- **Definition 4.10 ($p$-capacity)** (Evans–Gariepy, `evansgariepy2015`, Section 4.7.1,
printed p. 171). For $1 \le p < n$ and $A \subseteq \mathbb{R}^n$, the $p$-capacity of $A$ is
$\operatorname{Cap}_p(A) = \inf \{\int_{\mathbb{R}^n} |g|^p \, dx \mid (f, g) \in K^p,\;
A \subseteq \{f \ge 1\}^\circ\}$, taking values in $\mathbb{R}_{\ge 0}^\infty$. -/
def pCapacity {n : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (_ : InCapacitySpace p f g)
    (_ : A ⊆ interior {x | 1 ≤ f x}),
    ∫⁻ x, ‖g x‖ₑ ^ p

private lemma pCapacity_le_of_inCapacitySpace {n : ℕ} {p : ℝ} {A : Set (Euc n)}
    {f : Euc n → ℝ} {g : Euc n → Euc n}
    (hfg : InCapacitySpace p f g) (hA : A ⊆ interior {x | 1 ≤ f x}) :
    pCapacity p A ≤ ∫⁻ x, ‖g x‖ₑ ^ p :=
  iInf₂_le_of_le f g (iInf₂_le_of_le hfg hA le_rfl)

/-- **Remark (iii) on Definition 4.10** (Evans–Gariepy, `evansgariepy2015`, Section 4.7.1,
printed p. 171): $p$-capacity is monotone. -/
theorem pCapacity_mono {n : ℕ} {p : ℝ} {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B) :
    pCapacity p A ≤ pCapacity p B :=
  iInf₂_mono fun _ _ => iInf_mono fun _ => iInf_mono' fun hB => ⟨hAB.trans hB, le_rfl⟩

/-- The $p$-capacity of the empty set is `0` (for `p > 0`). -/
theorem pCapacity_empty {n : ℕ} {p : ℝ} (hp : 0 < p) :
    pCapacity p (∅ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  refine le_antisymm ?_ bot_le
  have h0 : InCapacitySpace p (fun _ : Euc n => (0 : ℝ)) (fun _ : Euc n => (0 : Euc n)) := by
    refine ⟨fun _ => le_rfl, MemLp.zero, MemLp.zero, ?_⟩
    intro i φ _ _
    simp
  have hle := pCapacity_le_of_inCapacitySpace h0 (empty_subset _)
  simpa [ENNReal.zero_rpow_of_pos hp] using hle

/-! ### Section 2: Capacity is an outer measure (Theorem 4.14) -/

/-- **Theorem 4.14 (Countable subadditivity of $p$-capacity)** (Evans–Gariepy, `evansgariepy2015`,
Section 4.7.1, printed p. 174). For $1 \le p < n$ and any sequence $(A_k)_{k \in \mathbb{N}}$ of
subsets of $\mathbb{R}^n$,
$\operatorname{Cap}_p(\bigcup_k A_k) \le \sum_k \operatorname{Cap}_p(A_k)$. -/
theorem pCapacity_iUnion_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    (A : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    pCapacity p (⋃ k, A k) ≤ ∑' k, pCapacity p (A k) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hterm_ne : ∀ k, pCapacity p (A k) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top hfin.ne (ENNReal.le_tsum (f := fun j => pCapacity p (A j)) k)
  -- For each `k`, choose `(f k, g k) ∈ K^p` with `0 ≤ f k ≤ 1`, `A k ⊆ interior {f k ≥ 1}`,
  -- and `∫⁻ ‖g k‖ₑ ^ p ≤ pCapacity p (A k) + ε / 2^(k + 1)`.
  have hchoose : ∀ k : ℕ, ∃ (f : Euc n → ℝ) (g : Euc n → Euc n),
      InCapacitySpace p f g ∧ (∀ x, f x ≤ 1) ∧ A k ⊆ interior {x | 1 ≤ f x} ∧
      (∫⁻ x, ‖g x‖ₑ ^ p) ≤ pCapacity p (A k) + (ε : ℝ≥0∞) / 2 ^ (k + 1) := by
    intro k
    have hpos : 0 < (ε : ℝ≥0∞) / 2 ^ (k + 1) :=
      ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne')
        (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    have hlt : pCapacity p (A k) < pCapacity p (A k) + (ε : ℝ≥0∞) / 2 ^ (k + 1) :=
      ENNReal.lt_add_right (hterm_ne k) hpos.ne'
    rcases (by simpa only [pCapacity, iInf_lt_iff, exists_prop] using hlt) with
      ⟨f₀, g₀, hfg₀, hAk₀, hle₀⟩
    obtain ⟨g, hfg, hle1, hge1⟩ := inCapacitySpace_min_const hp hpn hfg₀ zero_le_one
    refine ⟨fun x => min (f₀ x) 1, g, hfg, fun x => min_le_right _ _, ?_, ?_⟩
    · have hset : {x | 1 ≤ min (f₀ x) 1} = {x | 1 ≤ f₀ x} := by
        ext x; simp
      rwa [hset]
    · have hg_le : ∀ᵐ x ∂volume, ‖g x‖ₑ ^ p ≤ ‖g₀ x‖ₑ ^ p := by
        filter_upwards [hle1, hge1] with x hx1 hx2
        rcases le_total (f₀ x) 1 with hle | hle
        · rw [hx1 hle]
        · rw [hx2 hle, enorm_zero, ENNReal.zero_rpow_of_pos hp_pos]; exact bot_le
      exact (lintegral_mono_ae hg_le).trans hle₀.le
  choose f g hfg hf_le1 hAk hgle using hchoose
  -- Build the dominating function `h(x) = (∑' k, ‖g k x‖ₑ ^ p)^(1/p)` in `L^p`.
  let S : Euc n → ℝ≥0∞ := fun x => (∑' k, ‖g k x‖ₑ ^ p) ^ (1 / p)
  have hS_aem : AEMeasurable S volume :=
    (AEMeasurable.tsum fun k =>
      ((hfg k).2.2.1.aestronglyMeasurable.enorm.pow_const p)).pow_const (1 / p)
  have hS_lint : ∫⁻ x, (S x) ^ p = ∑' k, ∫⁻ x, ‖g k x‖ₑ ^ p := by
    have hpow : ∀ x, (S x) ^ p = ∑' k, ‖g k x‖ₑ ^ p := fun x => by
      dsimp only [S]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    simp_rw [hpow]
    exact lintegral_tsum fun k =>
      (hfg k).2.2.1.aestronglyMeasurable.enorm.pow_const p
  have hsum_le : (∑' k, ∫⁻ x, ‖g k x‖ₑ ^ p) ≤ (∑' k, pCapacity p (A k)) + (ε : ℝ≥0∞) := by
    calc ∑' k, ∫⁻ x, ‖g k x‖ₑ ^ p
        ≤ ∑' k, (pCapacity p (A k) + (ε : ℝ≥0∞) / 2 ^ (k + 1)) := ENNReal.tsum_le_tsum hgle
      _ = (∑' k, pCapacity p (A k)) + ∑' k, (ε : ℝ≥0∞) / 2 ^ (k + 1) := ENNReal.tsum_add
      _ = (∑' k, pCapacity p (A k)) + (ε : ℝ≥0∞) := by
          congr 1
          simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_left]
          have hgeom : ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ = 1 := by
            have h1 : ∀ k : ℕ, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ k := by
              intro k
              rw [pow_succ', ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                ENNReal.inv_pow]
            simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
            have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
              refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
              simpa [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm
            rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
          rw [hgeom, mul_one]
  have hS_fin_int : ∫⁻ x, (S x) ^ p < ⊤ := by
    rw [hS_lint]
    exact hsum_le.trans_lt (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.coe_lt_top⟩)
  have hS_lt_top : ∀ᵐ x ∂volume, S x < ⊤ := by
    have hae := ae_lt_top' (hS_aem.pow_const p) hS_fin_int.ne
    filter_upwards [hae] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hpt : (S x) ^ p = ⊤ := by rw [htop, ENNReal.top_rpow_of_pos hp_pos]
    exact lt_irrefl ⊤ (hpt ▸ hx)
  let h : Euc n → ℝ := fun x => (S x).toReal
  have hh_aem : AEStronglyMeasurable h volume := hS_aem.ennreal_toReal.aestronglyMeasurable
  have hh_enorm_ae : ∀ᵐ x ∂volume, ‖h x‖ₑ = S x := by
    filter_upwards [hS_lt_top] with x hx
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  have hh_mem : MemLp h (ENNReal.ofReal p) volume := by
    change eLpNorm h (ENNReal.ofReal p) volume < ⊤
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_ne_top hh_aem,
      ENNReal.toReal_ofReal hp_pos.le]
    have hcongr : (∫⁻ x, ‖h x‖ₑ ^ p) = ∫⁻ x, (S x) ^ p :=
      lintegral_congr_ae (hh_enorm_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [hcongr]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_fin_int.ne
  have hh_bound : ∀ k, ∀ᵐ x ∂volume, ‖g k x‖ ≤ h x := by
    intro k
    filter_upwards [hS_lt_top] with x hx
    have hle_e : ‖g k x‖ₑ ≤ S x := by
      have h1 : ‖g k x‖ₑ ^ p ≤ ∑' j, ‖g j x‖ₑ ^ p :=
        ENNReal.le_tsum (f := fun j => ‖g j x‖ₑ ^ p) k
      calc ‖g k x‖ₑ = (‖g k x‖ₑ ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        _ ≤ (∑' j, ‖g j x‖ₑ ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow h1 (by positivity)
    rw [← ofReal_norm (g k x)] at hle_e
    exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp hle_e
  obtain ⟨gSup, hgSup_in, hgSup_bd⟩ := inCapacitySpace_iSup hp hpn hfg hh_mem hh_bound
  have hcov : (⋃ k, A k) ⊆ interior {x | 1 ≤ ⨆ j, f j x} := by
    refine iUnion_subset fun k => (hAk k).trans (interior_mono fun x hx => ?_)
    have hbdd : BddAbove (Set.range fun j => f j x) := ⟨1, by rintro _ ⟨j, rfl⟩; exact hf_le1 j x⟩
    exact hx.trans (le_ciSup hbdd k)
  have hgSup_lint : ∫⁻ x, ‖gSup x‖ₑ ^ p ≤ ∫⁻ x, (S x) ^ p := by
    refine lintegral_mono_ae ?_
    filter_upwards [hgSup_bd, hh_enorm_ae] with x hx hxe
    refine ENNReal.rpow_le_rpow ?_ hp_pos.le
    rw [← hxe, ← ofReal_norm (gSup x), Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hx
  calc pCapacity p (⋃ k, A k)
      ≤ ∫⁻ x, ‖gSup x‖ₑ ^ p := pCapacity_le_of_inCapacitySpace hgSup_in hcov
    _ ≤ ∫⁻ x, (S x) ^ p := hgSup_lint
    _ = ∑' k, ∫⁻ x, ‖g k x‖ₑ ^ p := hS_lint
    _ ≤ (∑' k, pCapacity p (A k)) + (ε : ℝ≥0∞) := hsum_le

/-- **Theorem 4.14 ($p$-capacity as an outer measure)** (Evans–Gariepy, `evansgariepy2015`,
Section 4.7.1, printed p. 174). For $1 \le p < n$, `pCapacity p` defines a
`MeasureTheory.OuterMeasure` on $\mathbb{R}^n$. -/
def pCapacityOuterMeasure {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    OuterMeasure (EuclideanSpace ℝ (Fin n)) where
  measureOf := pCapacity p
  empty := pCapacity_empty (zero_lt_one.trans_le hp)
  mono := fun {_ _} h => pCapacity_mono h
  iUnion_nat := fun s _ => pCapacity_iUnion_le hp hpn s

@[simp]
theorem pCapacityOuterMeasure_apply {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    pCapacityOuterMeasure hp hpn A = pCapacity p A := rfl

/-! ### Section 3: Geometric properties of capacity (Theorem 4.15(i)–(iv)) -/

/-- **Theorem 4.15(i) (Outer regularity by open sets)** (Evans–Gariepy, `evansgariepy2015`,
Section 4.7.1, printed p. 175). For every $A \subseteq \mathbb{R}^n$,
$\operatorname{Cap}_p(A) =
\inf \{\operatorname{Cap}_p(U) \mid U \text{ open},\; A \subseteq U\}$. -/
theorem pCapacity_eq_iInf_isOpen {n : ℕ} {p : ℝ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    pCapacity p A = ⨅ (U : Set (EuclideanSpace ℝ (Fin n))) (_ : IsOpen U) (_ : A ⊆ U),
      pCapacity p U := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun U => le_iInf fun _ => le_iInf fun hAU => pCapacity_mono hAU
  · refine le_iInf fun f => le_iInf fun g => le_iInf fun hfg => le_iInf fun hA => ?_
    refine iInf_le_of_le (interior {x | 1 ≤ f x})
      (iInf_le_of_le isOpen_interior (iInf_le_of_le hA ?_))
    exact pCapacity_le_of_inCapacitySpace hfg subset_rfl

private lemma inCapacitySpace_comp_smul {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {r : ℝ} (hr : 0 < r) {f : Euc n → ℝ} {g : Euc n → Euc n}
    (hfg : InCapacitySpace p f g) :
    InCapacitySpace p (fun x => f (r⁻¹ • x)) (fun x => r⁻¹ • g (r⁻¹ • x)) ∧
      (∫⁻ x, ‖r⁻¹ • g (r⁻¹ • x)‖ₑ ^ p) =
        ENNReal.ofReal (r ^ ((n : ℝ) - p)) * ∫⁻ y, ‖g y‖ₑ ^ p := by
  rcases hfg with ⟨hf_nn, hf_mem, hg_mem, hweak⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpStar_pos : 0 < (n : ℝ) * p / ((n : ℝ) - p) :=
    div_pos (mul_pos (by linarith) hp_pos) (sub_pos.mpr hpn)
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  have hmeas_smul : Measurable (fun x : Euc n => r⁻¹ • x) :=
    (continuous_id.const_smul r⁻¹).measurable
  -- Change of variables helper: `∫⁻ x, φ (r⁻¹ • x) = ENNReal.ofReal (r ^ n) * ∫⁻ y, φ y`
  have hmap_smul : Measure.map (fun x : Euc n => r⁻¹ • x) (volume : Measure (Euc n)) =
      ENNReal.ofReal (r ^ n) • (volume : Measure (Euc n)) := by
    have h1 := Measure.map_addHaar_smul (volume : Measure (Euc n)) (inv_ne_zero hr.ne')
    rw [hfin, inv_pow, inv_inv, abs_of_pos (pow_pos hr n)] at h1
    exact h1
  have hlint_smul : ∀ φ : Euc n → ℝ≥0∞,
      (∫⁻ x, φ (r⁻¹ • x)) = ENNReal.ofReal (r ^ n) * ∫⁻ y, φ y := by
    intro φ
    let eR : Euc n ≃ᵐ Euc n :=
      (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit).toMeasurableEquiv
    have h1 := lintegral_map_equiv φ eR (μ := (volume : Measure (Euc n)))
    change (∫⁻ y, φ y ∂Measure.map (fun x : Euc n => r⁻¹ • x) volume) = ∫⁻ x, φ (r⁻¹ • x) at h1
    rw [← h1, hmap_smul, lintegral_smul_measure, smul_eq_mul]
  have hqmp : QuasiMeasurePreserving (fun x : Euc n => r⁻¹ • x) volume volume := by
    refine ⟨hmeas_smul, ?_⟩
    rw [hmap_smul]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hf_comp_aem : AEStronglyMeasurable (fun x => f (r⁻¹ • x)) volume :=
    hf_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hg_comp_aem : AEStronglyMeasurable (fun x => r⁻¹ • g (r⁻¹ • x)) volume :=
    (hg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).const_smul r⁻¹
  have hlint_g : (∫⁻ x, ‖r⁻¹ • g (r⁻¹ • x)‖ₑ ^ p) =
      ENNReal.ofReal (r ^ ((n : ℝ) - p)) * ∫⁻ y, ‖g y‖ₑ ^ p := by
    have h1 : ∀ x, ‖r⁻¹ • g (r⁻¹ • x)‖ₑ ^ p =
        ENNReal.ofReal (r ^ (-p)) * ‖g (r⁻¹ • x)‖ₑ ^ p := by
      intro x
      rw [enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hr.le),
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hr), Real.inv_rpow hr.le,
        ← Real.rpow_neg hr.le]
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      hlint_smul (fun y => ‖g y‖ₑ ^ p), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_add hr, show (-p) + (n : ℝ) = (n : ℝ) - p by ring]
  have hf_comp_mem : MemLp (fun x => f (r⁻¹ • x))
      (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
    change eLpNorm (fun x => f (r⁻¹ • x))
      (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume < ⊤
    have hpS_ne0 : ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpS_ne0 ENNReal.ofReal_ne_top hf_comp_aem,
      ENNReal.toReal_ofReal hpStar_pos.le,
      hlint_smul (fun y => ‖f y‖ₑ ^ ((n : ℝ) * p / ((n : ℝ) - p)))]
    have hfin_f : ∫⁻ y, ‖f y‖ₑ ^ ((n : ℝ) * p / ((n : ℝ) - p)) < ⊤ := by
      have h1 := hf_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpS_ne0 ENNReal.ofReal_ne_top
        hf_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hpStar_pos.le] at h1
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpStar_pos)] at h1
      exact lt_irrefl ⊤ h1
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_f.ne)
  have hg_comp_mem : MemLp (fun x => r⁻¹ • g (r⁻¹ • x)) (ENNReal.ofReal p) volume := by
    change eLpNorm (fun x => r⁻¹ • g (r⁻¹ • x)) (ENNReal.ofReal p) volume < ⊤
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top hg_comp_aem,
      ENNReal.toReal_ofReal hp_pos.le, hlint_g]
    have hfin_g : ∫⁻ y, ‖g y‖ₑ ^ p < ⊤ := by
      have h1 := hg_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hg_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le] at h1
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at h1
      exact lt_irrefl ⊤ h1
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_g.ne)
  have hweak_comp : HasWeakGradient (fun x => f (r⁻¹ • x)) (fun x => r⁻¹ • g (r⁻¹ • x)) := by
    intro i φ hφ hφs
    let ψ : Euc n → ℝ := fun y => φ (r • y)
    have hψ_cd : ContDiff ℝ 1 ψ := hφ.comp (contDiff_id.const_smul r)
    have hψ_supp : HasCompactSupport ψ :=
      hφs.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit)
    have hfd_ψ : ∀ y, fderiv ℝ ψ y (EuclideanSpace.single i 1) =
        r * fderiv ℝ φ (r • y) (EuclideanSpace.single i 1) := by
      intro y
      have h1 := ((hφ.differentiable one_ne_zero) (r • y)).hasFDerivAt
      have h2 : HasFDerivAt (fun z : Euc n => r • z) (r • ContinuousLinearMap.id ℝ (Euc n)) y :=
        (hasFDerivAt_id y).const_smul r
      have h3 : HasFDerivAt ψ ((fderiv ℝ φ (r • y)).comp
          (r • ContinuousLinearMap.id ℝ (Euc n))) y := h1.comp y h2
      rw [h3.fderiv]
      simp [smul_eq_mul]
    have hlhs : (∫ x, f (r⁻¹ • x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        r ^ n * ∫ y, f y * fderiv ℝ φ (r • y) (EuclideanSpace.single i 1) := by
      have h1 := Measure.integral_comp_inv_smul (volume : Measure (Euc n))
        (fun y => f y * fderiv ℝ φ (r • y) (EuclideanSpace.single i 1)) r
      rw [hfin, abs_of_pos (pow_pos hr n), smul_eq_mul] at h1
      simpa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using h1
    have hrhs : (∫ x, (r⁻¹ • g (r⁻¹ • x)) i * φ x) =
        r ^ n * (r⁻¹ * ∫ y, g y i * ψ y) := by
      have h1 := Measure.integral_comp_inv_smul (volume : Measure (Euc n))
        (fun y => (r⁻¹ * g y i) * φ (r • y)) r
      rw [hfin, abs_of_pos (pow_pos hr n), smul_eq_mul] at h1
      have h2 : (∫ y, (r⁻¹ * g y i) * φ (r • y)) = r⁻¹ * ∫ y, g y i * ψ y := by
        simp_rw [mul_assoc, integral_const_mul]; rfl
      rw [← h2]
      simpa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using h1
    have hw := hweak i ψ hψ_cd hψ_supp
    simp_rw [hfd_ψ, show ∀ y, f y * (r * fderiv ℝ φ (r • y) (EuclideanSpace.single i 1)) =
      r * (f y * fderiv ℝ φ (r • y) (EuclideanSpace.single i 1)) by intro y; ring,
      integral_const_mul] at hw
    rw [hlhs, hrhs]
    have hdiv : (∫ y, f y * fderiv ℝ φ (r • y) (EuclideanSpace.single i 1)) =
        -(r⁻¹ * ∫ y, g y i * ψ y) := by
      have := congrArg (fun t => r⁻¹ * t) hw
      simp only [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, mul_neg] at this
      exact this
    rw [hdiv]; ring
  exact ⟨⟨fun x => hf_nn (r⁻¹ • x), hf_comp_mem, hg_comp_mem, hweak_comp⟩, hlint_g⟩

/-- **Theorem 4.15(ii) (Scaling of $p$-capacity)** (Evans–Gariepy, `evansgariepy2015`,
Section 4.7.1, printed p. 175). For $1 \le p < n$, $r > 0$, and $A \subseteq \mathbb{R}^n$,
$\operatorname{Cap}_p(r A) = r^{n-p} \operatorname{Cap}_p(A)$. -/
theorem pCapacity_smul {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {r : ℝ} (hr : 0 < r) (A : Set (EuclideanSpace ℝ (Fin n))) :
    pCapacity p (r • A) = ENNReal.ofReal (r ^ ((n : ℝ) - p)) * pCapacity p A := by
  have hle : ∀ {r : ℝ} (hr : 0 < r) (B : Set (Euc n)),
      pCapacity p (r • B) ≤ ENNReal.ofReal (r ^ ((n : ℝ) - p)) * pCapacity p B := by
    intro r hr B
    have hc0 : ENNReal.ofReal (r ^ ((n : ℝ) - p)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
    have hc_top : ENNReal.ofReal (r ^ ((n : ℝ) - p)) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc_top)]
    refine le_iInf fun f => le_iInf fun g => le_iInf fun hfg => le_iInf fun hB => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc_top), mul_comm]
    obtain ⟨hfg', hlint'⟩ := inCapacitySpace_comp_smul hp hpn hr hfg
    have hcov : r • B ⊆ interior {x | 1 ≤ f (r⁻¹ • x)} := by
      let hhomeo : Euc n ≃ₜ Euc n := Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit
      have hset : {x : Euc n | 1 ≤ f (r⁻¹ • x)} = hhomeo '' {y : Euc n | 1 ≤ f y} := by
        ext x; constructor
        · intro hx
          refine ⟨r⁻¹ • x, hx, ?_⟩
          change r • (r⁻¹ • x) = x
          rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        · rintro ⟨y, hy, rfl⟩
          change 1 ≤ f (r⁻¹ • (r • y))
          rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [hset, ← hhomeo.image_interior]
      exact image_mono hB
    rw [← hlint']
    exact pCapacity_le_of_inCapacitySpace hfg' hcov
  refine le_antisymm (hle hr A) ?_
  have hback := hle (inv_pos.mpr hr) (r • A)
  have hsmul_cancel : r⁻¹ • (r • A) = A := by
    ext x; simp [smul_smul, inv_mul_cancel₀ hr.ne']
  rw [hsmul_cancel] at hback
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (r ^ ((n : ℝ) - p)))) hback
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    Real.inv_rpow hr.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne',
    ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

private lemma locInt_of_memLp {n : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {E' : Type*} [NormedAddCommGroup E'] {f : Euc n → E'}
    (hf : MemLp f (ENNReal.ofReal q) volume) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have : Fact (volume K < ⊤) := ⟨hK.measure_lt_top⟩
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  exact (hf.restrict K).integrable hq1

private lemma inCapacitySpace_comp_affineIsometry {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    (e : Euc n ≃ᵃⁱ[ℝ] Euc n) {f : Euc n → ℝ} {g : Euc n → Euc n}
    (hfg : InCapacitySpace p f g) :
    InCapacitySpace p (fun x => f (e.symm x)) (fun x => e.linearIsometryEquiv (g (e.symm x))) ∧
      (∫⁻ x, ‖e.linearIsometryEquiv (g (e.symm x))‖ₑ ^ p) = ∫⁻ y, ‖g y‖ₑ ^ p := by
  rcases hfg with ⟨hf_nn, hf_mem, hg_mem, hweak⟩
  let L : Euc n ≃ₗᵢ[ℝ] Euc n := e.linearIsometryEquiv
  have he_eq : ∀ y, e y = L y + e 0 := fun y => by
    have h1 := e.map_vadd (0 : Euc n) y
    simpa [vadd_eq_add, L] using h1
  have hmp_e : MeasurePreserving e volume volume := by
    have hmp_L : MeasurePreserving L volume volume := L.measurePreserving
    have hmp_add : MeasurePreserving (fun y : Euc n => y + e 0) volume volume :=
      measurePreserving_add_right volume (e 0)
    have hcomp : (e : Euc n → Euc n) = (fun y => y + e 0) ∘ L := funext he_eq
    rw [hcomp]
    exact hmp_add.comp hmp_L
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    hmp_e.symm e.toHomeomorph.toMeasurableEquiv
  have hlint_g : (∫⁻ x, ‖L (g (e.symm x))‖ₑ ^ p) = ∫⁻ y, ‖g y‖ₑ ^ p := by
    have hnorm : ∀ x, ‖L (g (e.symm x))‖ₑ ^ p = ‖g (e.symm x)‖ₑ ^ p := fun x => by
      rw [L.enorm_map]
    simp_rw [hnorm]
    exact hmp_symm.lintegral_comp_emb e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun y => ‖g y‖ₑ ^ p)
  have hf_comp_mem : MemLp (fun x => f (e.symm x))
      (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume :=
    hf_mem.comp_measurePreserving hmp_symm
  have hg_comp_mem : MemLp (fun x => L (g (e.symm x))) (ENNReal.ofReal p) volume :=
    (hg_mem.comp_measurePreserving hmp_symm).norm.mono'
      (L.continuous.comp_aestronglyMeasurable
        (hg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hmp_symm.quasiMeasurePreserving))
      (Eventually.of_forall fun x => le_of_eq (L.norm_map _))
  have hweak_comp : HasWeakGradient (fun x => f (e.symm x)) (fun x => L (g (e.symm x))) := by
    intro i φ hφ hφs
    let ψ : Euc n → ℝ := fun y => φ (e y)
    have he_cd : ContDiff ℝ 1 (e : Euc n → Euc n) := by
      have hcomp : (e : Euc n → Euc n) = fun y => L y + e 0 := funext he_eq
      rw [hcomp]
      exact L.toContinuousLinearMap.contDiff.add contDiff_const
    have hψ_cd : ContDiff ℝ 1 ψ := hφ.comp he_cd
    have hψ_supp : HasCompactSupport ψ := hφs.comp_homeomorph e.toHomeomorph
    have hfd_ψ : ∀ y v, fderiv ℝ ψ y v = fderiv ℝ φ (e y) (L v) := by
      intro y v
      have h1 := ((hφ.differentiable one_ne_zero) (e y)).hasFDerivAt
      have h2 : HasFDerivAt (e : Euc n → Euc n) L.toContinuousLinearMap y := by
        have hcomp : (e : Euc n → Euc n) = fun z => L z + e 0 := funext he_eq
        rw [hcomp]
        exact (L.toContinuousLinearMap.hasFDerivAt (x := y)).add_const (e 0)
      have h3 : HasFDerivAt ψ ((fderiv ℝ φ (e y)).comp L.toContinuousLinearMap) y := h1.comp y h2
      rw [h3.fderiv]; rfl
    let w : Euc n := L.symm (EuclideanSpace.single i 1)
    have hw_exp : w = ∑ j : Fin n, w j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    have hL_w : L w = EuclideanSpace.single i 1 := L.apply_symm_apply _
    have hlhs : (∫ x, f (e.symm x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ y, f y * fderiv ℝ φ (e y) (L w) := by
      rw [hL_w]
      have h1 := hmp_e.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x => f (e.symm x) * fderiv ℝ φ x (EuclideanSpace.single i 1))
      simpa using h1.symm
    have hpStar_ge1 : 1 ≤ (n : ℝ) * p / ((n : ℝ) - p) := by
      have hsub : 0 < (n : ℝ) - p := sub_pos.mpr hpn
      rw [le_div_iff₀ hsub]; nlinarith
    have hf_loc : LocallyIntegrable f volume := locInt_of_memLp hpStar_ge1 hf_mem
    have hlhs2 : (∫ y, f y * fderiv ℝ φ (e y) (L w)) =
        ∑ j : Fin n, w j * ∫ y, f y * fderiv ℝ ψ y (EuclideanSpace.single j 1) := by
      have hpt : ∀ y, f y * fderiv ℝ φ (e y) (L w) =
          ∑ j : Fin n, w j * (f y * fderiv ℝ ψ y (EuclideanSpace.single j 1)) := by
        intro y
        rw [← hfd_ψ y w]
        conv_lhs => rw [hw_exp]
        rw [_root_.map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]; ring
      simp_rw [hpt]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      · intro j _
        have hsupp_dψ : HasCompactSupport (fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1)) :=
          (hψ_supp.fderiv ℝ).comp_left
            (g := fun T : Euc n →L[ℝ] ℝ => T (EuclideanSpace.single j 1)) rfl
        exact (hf_loc.integrable_smul_right_of_hasCompactSupport
          ((hψ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const) hsupp_dψ).const_mul
          (w j)
    have hrhs : (∫ x, (L (g (e.symm x))) i * φ x) =
        ∑ j : Fin n, w j * ∫ y, g y j * ψ y := by
      have h1 := hmp_e.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x => (L (g (e.symm x))) i * φ x)
      rw [← h1]
      have hcoord : ∀ y, (L (g y)) i = ∑ j : Fin n, w j * g y j := by
        intro y
        have hinner : (L (g y)) i = inner ℝ (L (g y)) (EuclideanSpace.single i 1) := by
          rw [PiLp.inner_apply, Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hinner, ← hL_w, L.inner_map_map, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      have hpt : ∀ y, (L (g (e.symm (e y)))) i * φ (e y) =
          ∑ j : Fin n, w j * (g y j * ψ y) := by
        intro y
        simp only [e.symm_apply_apply, hcoord y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hpt]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      · intro j _
        have hgj : MemLp (fun y => g y j) (ENNReal.ofReal p) volume :=
          hg_mem.norm.mono'
            ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
              hg_mem.aestronglyMeasurable)
            (Eventually.of_forall fun y => PiLp.norm_apply_le (g y) j)
        exact ((locInt_of_memLp hp hgj).integrable_smul_right_of_hasCompactSupport
          hψ_cd.continuous hψ_supp).const_mul (w j)
    rw [hlhs, hlhs2, hrhs, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hweak j ψ hψ_cd hψ_supp, mul_neg]
  exact ⟨⟨fun x => hf_nn (e.symm x), hf_comp_mem, hg_comp_mem, hweak_comp⟩, hlint_g⟩

/-- **Theorem 4.15(iii) (Affine isometry invariance of $p$-capacity)** (Evans–Gariepy,
`evansgariepy2015`, Section 4.7.1, printed p. 175). For $1 \le p < n$, every affine isometry
$e : \mathbb{R}^n \simeq_{ai} \mathbb{R}^n$, and every $A \subseteq \mathbb{R}^n$,
$\operatorname{Cap}_p(e(A)) = \operatorname{Cap}_p(A)$. -/
theorem pCapacity_affineIsometry {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    pCapacity p (e '' A) = pCapacity p A := by
  have hle : ∀ (e : Euc n ≃ᵃⁱ[ℝ] Euc n) (B : Set (Euc n)),
      pCapacity p (e '' B) ≤ pCapacity p B := by
    intro e B
    refine le_iInf fun f => le_iInf fun g => le_iInf fun hfg => le_iInf fun hB => ?_
    obtain ⟨hfg', hlint'⟩ := inCapacitySpace_comp_affineIsometry hp hpn e hfg
    have hcov : e '' B ⊆ interior {x | 1 ≤ f (e.symm x)} := by
      have hset : {x : Euc n | 1 ≤ f (e.symm x)} = e.toHomeomorph '' {y : Euc n | 1 ≤ f y} := by
        ext x; constructor
        · intro hx; exact ⟨e.symm x, hx, by simp⟩
        · rintro ⟨y, hy, rfl⟩; simpa using hy
      rw [hset, ← e.toHomeomorph.image_interior]
      exact image_mono hB
    rw [← hlint']
    exact pCapacity_le_of_inCapacitySpace hfg' hcov
  refine le_antisymm (hle e A) ?_
  have hback := hle e.symm (e '' A)
  have hcancel : e.symm '' (e '' A) = A := by
    ext x; simp
  rwa [hcancel] at hback

/-- **Theorem 4.15(iii) (Translation invariance of $p$-capacity)** (Evans–Gariepy,
`evansgariepy2015`, Section 4.7.1, printed p. 175). For $1 \le p < n$, $x_0 \in \mathbb{R}^n$, and
$A \subseteq \mathbb{R}^n$, $\operatorname{Cap}_p(x_0 + A) = \operatorname{Cap}_p(A)$. -/
theorem pCapacity_vadd {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    pCapacity p (x₀ +ᵥ A) = pCapacity p A := by
  have h := pCapacity_affineIsometry hp hpn (AffineIsometryEquiv.constVAdd ℝ (Euc n) x₀) A
  have himg : (AffineIsometryEquiv.constVAdd ℝ (Euc n) x₀) '' A = x₀ +ᵥ A := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set]
    rfl
  rwa [himg] at h

/-- **Theorem 4.15(iv) ($p$-capacity of open balls)** (Evans–Gariepy, `evansgariepy2015`,
Section 4.7.1, printed p. 175). For $1 \le p < n$, $x \in \mathbb{R}^n$, and $r > 0$,
$\operatorname{Cap}_p(B(x, r)) = r^{n-p} \operatorname{Cap}_p(B(0, 1))$. -/
theorem pCapacity_ball {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    pCapacity p (Metric.ball x r) =
      ENNReal.ofReal (r ^ ((n : ℝ) - p)) *
        pCapacity p (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hball : Metric.ball x r = x +ᵥ (r • Metric.ball (0 : Euc n) 1) := by
    ext y
    simp only [Metric.mem_ball, dist_eq_norm, Set.mem_vadd_set, Set.mem_smul_set,
      vadd_eq_add, sub_zero]
    constructor
    · intro hy
      refine ⟨y - x, ⟨r⁻¹ • (y - x), ?_, ?_⟩, by abel⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact (inv_mul_lt_iff₀ hr).mpr (by simpa [mul_one] using hy)
      · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      simpa using mul_lt_mul_of_pos_left hz hr
  rw [hball, pCapacity_vadd hp hpn x, pCapacity_smul hp hpn hr]

/-- **Theorem 4.15(iv) ($p$-capacity of closed balls)** (Evans–Gariepy, `evansgariepy2015`,
Section 4.7.1, printed p. 175). For $1 \le p < n$, $x \in \mathbb{R}^n$, and $r > 0$,
$\operatorname{Cap}_p(\overline{B}(x, r)) = r^{n-p} \operatorname{Cap}_p(\overline{B}(0, 1))$. -/
theorem pCapacity_closedBall {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    pCapacity p (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ ((n : ℝ) - p)) *
        pCapacity p (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hball : Metric.closedBall x r = x +ᵥ (r • Metric.closedBall (0 : Euc n) 1) := by
    ext y
    simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_vadd_set, Set.mem_smul_set,
      vadd_eq_add, sub_zero]
    constructor
    · intro hy
      refine ⟨y - x, ⟨r⁻¹ • (y - x), ?_, ?_⟩, by abel⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact (inv_mul_le_iff₀ hr).mpr (by simpa [mul_one] using hy)
      · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      simpa using mul_le_mul_of_nonneg_left hz hr.le
  rw [hball, pCapacity_vadd hp hpn x, pCapacity_smul hp hpn hr]

end

end AnalysisBase.Sobolev
