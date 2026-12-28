/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.BoundaryHolderMollify

/-!
# `BoundaryHolder`, step (b3): the smooth Hölder estimate for the mollified reflected pair

Record: `docs/proposals/GR-BOUNDARY-HOLDER.md`.

* `memLp_continuous_box`: a continuous function is in `L^p` of a bounded box;
* `mollU_holder_T`: for the mollified reflected pair `ũ = mollU` and the source `mollA + ω(ε)`,
  `0 < s' < s ≤ T`, `x ∈ Ω̄` (the upper time `s = T` is allowed, since the mollified inequality
  `mollU_inequality_V` is used only on the open slab `(s', s) × V`, where `z.1 < s ≤ T`):
  `ũ(s',x) ≤ ũ(s,x) + C (s-s')^κ (‖mollA + ω(ε)‖_{L^{q'}((s',s)×V)} + 1)`, with `C` independent
  of `ε` (for `2ε ≤ minᵢ ℓᵢ`), `s'`, `s`, `x`; it uses `lem_holder_smooth'` and
  `young_sup_of_young` of `RelaxedHolderSmooth.lean`;
* `mollU_holder`: the same estimate for `s < T`, a corollary of `mollU_holder_T`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function Papers.GomesRicciardi2026
open scoped ContDiff ENNReal
open AnalysisBase.Domains (boxFold boxFoldSign boxInterfaces expandedBox)

namespace GomesRicciardiChallenge

variable {N : ℕ}

theorem abs_le_vnorm' (p : Point N) (i : Fin N) : |p i| ≤ vnorm p := by
  unfold vnorm
  refine Real.abs_le_sqrt ?_
  have : p ⬝ p = ∑ j, p j * p j := rfl
  rw [this, sq]
  exact Finset.single_le_sum (f := fun j => p j * p j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- A continuous function on `ℝ × ℝᴺ` is in `L^p` of the slab over a bounded box. -/
theorem memLp_continuous_box {α : SpaceTime N → ℝ} (hα : Continuous α) (p : ENNReal) (s t : ℝ)
    (lo hi : Point N) : MemLp α p (volume.restrict (Ioo s t ×ˢ boxOpen lo hi)) := by
  have hK : IsCompact (Icc s t ×ˢ Icc lo hi : Set (SpaceTime N)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hα.continuousOn
  have hsub : Ioo s t ×ˢ boxOpen lo hi ⊆ (Icc s t ×ˢ Icc lo hi : Set (SpaceTime N)) :=
    prod_mono Ioo_subset_Icc_self (AnalysisBase.Domains.boxOpen_subset_Icc lo hi)
  have hfin : IsFiniteMeasure (volume.restrict (Ioo s t ×ˢ boxOpen lo hi)) :=
    by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hsub) hK.measure_lt_top
  refine MemLp.of_bound hα.aestronglyMeasurable B ?_
  have hm : MeasurableSet (Ioo s t ×ˢ boxOpen lo hi) :=
    measurableSet_Ioo.prod (isOpen_boxOpen lo hi).measurableSet
  exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx => hB x (hsub hx))

section Mollified

variable {a b : Point N} {T ε : ℝ} {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N}
  {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ}
  {q r C : ℝ}

/-- **The smooth Hölder estimate up to the terminal time `s = T`** (the paper's `lem:holder`,
smooth case, applied to `(ũ, ᾱ ⋆ ρ_ε + ω(ε))` on `V = ` `enlargedBox`, `V₀ = Ω̄`, `δ = m/2`,
`m ≤ minᵢ ℓᵢ`), for `0 < s' < s ≤ T` and `ε ≤ m/2`; the constant `C'` does not depend on the pair
`d`, `λ`, `ε`, `s'`, `s`, `x`. -/
theorem mollU_holder_T (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {CH θ ς : ℝ} (hCH : 0 ≤ CH) (hθ : 0 < θ) (hθr : θ ≤ r) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    (h7 : (N : ℝ) * (q - 1) < r) {m : ℝ} (hm : 0 < m) (hmab : ∀ i, m ≤ b i - a i) :
    ∃ C' : ℝ, ∀ {d : RelaxedData N}, d.IsAdmissible a b T H uT q r → ∀ {lam : ℝ},
      (∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) →
      ∀ {ε : ℝ} (hε : 0 < ε), 2 * ε ≤ m → ∀ {s' s : ℝ}, 0 < s' → s' < s → s ≤ T →
      ∀ {x : Point N}, x ∈ Icc a b →
      mollU a b T ε lam hε uT d (s', x) ≤ mollU a b T ε lam hε uT d (s, x) +
        C' * (s - s') ^ holderKappa N q r *
        ((eLpNorm (fun z => mollA a b T ε hε d z + omegaBound a b T ε lam uT d CH θ ς r)
          (ENNReal.ofReal (conjExp q))
          (volume.restrict (Ioo s' s ×ˢ enlargedBox a b))).toReal + 1) := by
  have hab := hp.box_nondeg
  have hq := hp.q_gt
  have hr := hp.r_gt
  have hN : 0 < N := hp.dim_pos
  obtain ⟨K0, hK0, hY0⟩ := young_lagrangian_bound hp
  have hHt : ∀ y ∈ enlargedBox a b, ∀ g ξ : Point N,
      -(K0 * (vnorm ξ ^ conjExp r + 1)) ≤ foldHam a b (Hext a b H) y g + g ⬝ ξ := by
    intro y hy g ξ
    have hx₀ := enlargedBox_subset_Icc_exp hab hy
    have hfold : boxFold a b y ∈ Icc a b :=
      AnalysisBase.Domains.mapsTo_boxFold (fun i => (hab i).le) hx₀
    exact Hext_young hab hCH hς hH (Y := fun ξ => -(K0 * (vnorm ξ ^ conjExp r + 1)))
      (fun y hy g ξ => hY0 y hy g ξ) hfold g ξ
  obtain ⟨K, hK, hYs⟩ := young_sup_of_young (H := foldHam a b (Hext a b H))
    (S := enlargedBox a b) hr ⟨K0, hK0, hHt⟩
  have hδ : 0 < m / 2 := by positivity
  obtain ⟨C', hC'⟩ := lem_holder_smooth' (H := foldHam a b (Hext a b H)) hq hr hN hK h7 hδ
    hp.time_pos
  refine ⟨C', fun {d} hd {lam} hlam {ε} hε hε2 {s' s} hs' hss' hsT {x} hx => ?_⟩
  have hsm := mollU_contDiff hp hHe hd hlam hε
  have hAsm := mollA_contDiff hp hHe hd hlam hε
  have hαc : Continuous fun z => mollA a b T ε hε d z + omegaBound a b T ε lam uT d CH θ ς r :=
    hAsm.continuous.add continuous_const
  have hdist : ∀ x ∈ Icc a b, ∀ y, vnorm (y - x) < m / 2 → y ∈ enlargedBox a b := by
    intro x hx y hy i _
    have h1 := abs_le_vnorm' (y - x) i
    have h2 : |y i - x i| < m / 2 := by simpa using lt_of_le_of_lt h1 hy
    have h3 := abs_lt.1 h2
    have h4 := hmab i
    have h5 := hx.1 i
    have h6 := hx.2 i
    constructor <;> linarith [h3.1, h3.2]
  have hmeas : MeasurableSet (enlargedBox a b) := (isOpen_boxOpen _ _).measurableSet
  have key := hC' (V0 := Icc a b) hmeas hYs hdist (ta := 0) (tb := T) (s := s') (t := s)
    (by ring) hs'.le hss' hsT (v := mollU a b T ε lam hε uT d)
    (α := fun z => mollA a b T ε hε d z + omegaBound a b T ε lam uT d CH θ ς r)
    hsm.continuous.continuousOn
    (fun z _ => (hsm.differentiable (by simp)) z)
    (fun z hz => mollU_inequality_V hp hHe hCH hθ hθr hς hH hd hlam hε
      (fun i => by linarith [hmab i]) ⟨hs'.trans hz.1.1, hz.1.2.trans_le hsT⟩ hz.2) hαc
    (memLp_continuous_box hαc _ _ _ _ _) hx
  exact key

/-- **The smooth Hölder estimate for the mollified reflected pair** (the paper's `lem:holder`,
smooth case, applied to `(ũ, ᾱ ⋆ ρ_ε + ω(ε))` on `V = ` `enlargedBox`, `V₀ = Ω̄`, `δ = m/2`,
`m ≤ minᵢ ℓᵢ`), for `0 < s' < s < T` and `ε ≤ m/2`; the constant `C'` does not depend on the pair
`d`, `λ`, `ε`, `s'`, `s`, `x`. -/
theorem mollU_holder (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {CH θ ς : ℝ} (hCH : 0 ≤ CH) (hθ : 0 < θ) (hθr : θ ≤ r) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    (h7 : (N : ℝ) * (q - 1) < r) {m : ℝ} (hm : 0 < m) (hmab : ∀ i, m ≤ b i - a i) :
    ∃ C' : ℝ, ∀ {d : RelaxedData N}, d.IsAdmissible a b T H uT q r → ∀ {lam : ℝ},
      (∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) →
      ∀ {ε : ℝ} (hε : 0 < ε), 2 * ε ≤ m → ∀ {s' s : ℝ}, 0 < s' → s' < s → s < T →
      ∀ {x : Point N}, x ∈ Icc a b →
      mollU a b T ε lam hε uT d (s', x) ≤ mollU a b T ε lam hε uT d (s, x) +
        C' * (s - s') ^ holderKappa N q r *
        ((eLpNorm (fun z => mollA a b T ε hε d z + omegaBound a b T ε lam uT d CH θ ς r)
          (ENNReal.ofReal (conjExp q))
          (volume.restrict (Ioo s' s ×ˢ enlargedBox a b))).toReal + 1) := by
  obtain ⟨C', hC'⟩ := mollU_holder_T hp hHe hCH hθ hθr hς hH h7 hm hmab
  refine ⟨C', fun {d} hd {lam} hlam {ε} hε hε2 {s' s} hs' hss' hsT {x} hx => ?_⟩
  exact hC' hd hlam hε hε2 hs' hss' hsT.le hx

end Mollified

end GomesRicciardiChallenge

end
