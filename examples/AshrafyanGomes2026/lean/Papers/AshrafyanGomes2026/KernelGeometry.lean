/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.KernelDisk

/-!
# Proposition 4.2: the geometry of the zero-trace kernel

`𝒦₀ = {0}` unless `Ω` is a disk, and on the disk `B_R(c)`, `𝒦₀ = span{q₀}`
(`prop:dense_kernel_geometry`, line 844 of `main_lipschitz_final.tex`). The proof follows
the paper (lines 855–900): an element of `𝒦₀` is a polynomial (Lemma 4.1) vanishing on `∂Ω`
(`kernelPoly_eq_zero_on_frontier`); an affine one vanishes identically (maximum principle); if
its quadratic coefficient is nonzero, completing the square gives `∂Ω ⊆ ∂B`, the maximum
principle gives `Ω ⊆ B`, and since the convex set `B` does not meet `∂Ω` and meets `Ω`, `B ⊆ Ω`.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Topology Metric

/-- **Proposition 4.2**, first part (`prop:dense_kernel_geometry`, line 844): `𝒦₀ = {0}` unless
`Ω` is a disk. The paper assumes `Ω` bounded, connected and Lipschitz; the proof uses the
Lipschitz property only through `hext`: every boundary point is a limit of interior points of the
complement, which a Lipschitz domain satisfies. -/
theorem zeroTraceKernel_ae_eq_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) (hext : frontier Ω ⊆ closure (interior Ωᶜ))
    (hnd : ∀ c R, 0 < R → Ω ≠ euclDisk c R) {q : ℝ × ℝ → ℝ} (hq : q ∈ zeroTraceKernel Ω) :
    q =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨hW, hTD⟩ := hq
  obtain ⟨a, b, c, d, hqP⟩ := exists_ae_eq_kernelPoly hΩ hc hW.1 hTD
  have hfr := kernelPoly_eq_zero_on_frontier hΩ hext hW hqP
  have hne := hc.nonempty
  by_cases ha : a = 0
  · subst ha
    obtain ⟨rfl, rfl, rfl⟩ := kernelPoly_eq_zero_of_affine hΩ hb hne hfr
    refine hqP.trans (Eventually.of_forall fun x => ?_)
    simp [kernelPoly]
  · exfalso
    set b' := b / a
    set c' := c / a
    set d' := d / a
    have hP' : ∀ x, kernelPoly a b c d x = a * kernelPoly 1 b' c' d' x := by
      intro x
      simp only [kernelPoly, b', c', d']
      field_simp
    have hfr' : ∀ z ∈ frontier Ω, kernelPoly 1 b' c' d' z = 0 := fun z hz => by
      have := hfr z hz
      rw [hP'] at this
      exact (mul_eq_zero.mp this).resolve_left ha
    have hneg := kernelPoly_neg_of_frontier hΩ hb zero_le_one (by norm_num) hfr'
    set c₀ : ℝ × ℝ := (-b', -c')
    set Rsq := b' ^ 2 + c' ^ 2 - 2 * d'
    have hform : ∀ x : ℝ × ℝ, kernelPoly 1 b' c' d' x =
        ((x.1 - c₀.1) ^ 2 + (x.2 - c₀.2) ^ 2 - Rsq) / 2 := by
      intro x
      simp only [kernelPoly, c₀, Rsq]
      ring
    obtain ⟨p, hp⟩ := hne
    have hRpos : 0 < Rsq := by
      have := hneg p hp
      rw [hform] at this
      nlinarith [sq_nonneg (p.1 - c₀.1), sq_nonneg (p.2 - c₀.2)]
    set R := √Rsq
    have hR : 0 < R := Real.sqrt_pos.mpr hRpos
    have hR2 : R ^ 2 = Rsq := Real.sq_sqrt hRpos.le
    -- `Ω ⊆ B` by the maximum principle
    have hsub1 : Ω ⊆ euclDisk c₀ R := fun x hx => by
      have := hneg x hx
      rw [hform] at this
      show _ < R ^ 2
      rw [hR2]
      linarith
    -- `B ⊆ Ω`: the convex set `B` meets `Ω` and does not meet `∂Ω`
    have hsub2 : euclDisk c₀ R ⊆ Ω := by
      have hdisj : Disjoint Ω (closure Ω)ᶜ := disjoint_compl_right.mono_left subset_closure
      refine (isConnected_euclDisk hR).isPreconnected.subset_left_of_subset_union hΩ
        isClosed_closure.isOpen_compl hdisj ?_ ⟨p, hsub1 hp, hp⟩
      intro x hx
      by_cases hxcl : x ∈ closure Ω
      · left
        by_contra hxΩ
        have hfx : x ∈ frontier Ω := ⟨hxcl, by rwa [hΩ.interior_eq]⟩
        have h0 := hfr' x hfx
        rw [hform] at h0
        have : (x.1 - c₀.1) ^ 2 + (x.2 - c₀.2) ^ 2 < R ^ 2 := hx
        rw [hR2] at this
        linarith
      · exact Or.inr hxcl
    exact hnd c₀ R hR (hsub1.antisymm hsub2)

/-- **Proposition 4.2**, second part: on the disk `B_R(c)`, `𝒦₀ = span{q₀}`, as functions up to
equality a.e. -/
theorem mem_zeroTraceKernel_euclDisk_iff (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) (q : ℝ × ℝ → ℝ) :
    q ∈ zeroTraceKernel (euclDisk c R) ↔
      ∃ t : ℝ, q =ᵐ[volume.restrict (euclDisk c R)] fun p => t * diskGenerator c R p := by
  have hDo := isOpen_euclDisk c R
  have hDb := isBounded_euclDisk (c := c) hR
  have hDc := isConnected_euclDisk (c := c) hR
  have hDext := frontier_euclDisk_subset_closure (c := c) hR
  constructor
  · rintro ⟨hW, hTD⟩
    obtain ⟨a, b, c', d, hqP⟩ := exists_ae_eq_kernelPoly hDo hDc hW.1 hTD
    have hfr := kernelPoly_eq_zero_on_frontier hDo hDext hW hqP
    -- `q - a q₀` is affine and vanishes on the circle
    have hfr2 : ∀ z ∈ frontier (euclDisk c R), kernelPoly 0 (b + a * c.1) (c' + a * c.2)
        (d - a * ((c.1 ^ 2 + c.2 ^ 2 - R ^ 2) / 2)) z = 0 := by
      intro z hz
      have h1 := hfr z hz
      have h2 : (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 = R ^ 2 := frontier_euclDisk_subset c R hz
      simp only [kernelPoly] at h1 ⊢
      linear_combination h1 - a / 2 * h2
    obtain ⟨hb0, hc0, hd0⟩ := kernelPoly_eq_zero_of_affine hDo hDb hDc.nonempty hfr2
    refine ⟨a, hqP.trans (Eventually.of_forall fun p => ?_)⟩
    simp only [kernelPoly, diskGenerator]
    linear_combination p.1 * hb0 + p.2 * hc0 + hd0
  · rintro ⟨t, ht⟩
    refine mem_zeroTraceKernel_congr_ae ⟨(memW110_diskGenerator hR).const_mul t, ?_⟩ ht
    have e : (fun p => t * diskGenerator c R p) =
        kernelPoly t (-t * c.1) (-t * c.2) (t * ((c.1 ^ 2 + c.2 ^ 2 - R ^ 2) / 2)) := by
      funext p
      simp only [diskGenerator, kernelPoly]
      ring
    rw [e]
    exact TD2VanishesOn_kernelPoly _ _ _ _ _

end CrowdCollision
