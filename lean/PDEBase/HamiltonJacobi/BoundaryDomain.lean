/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Geometry of a domain given by a regular defining function

These are geometric prerequisites for Theorems E.3 and E.5 of Tran,
*Hamilton–Jacobi Equations: Theory and Applications*
(`appendix-boundary-value.tex`, lines 133–148 and 209–230).

The strict sublevel set of a continuous defining function is open. If its gradient is
nonzero at every zero, its closure is the nonpositive sublevel set and its frontier is
the zero set. The reverse closure inclusion follows from Fermat's theorem: a zero
outside the closure of the strict sublevel set would be a local minimum.

For a smooth defining function of a bounded domain, a fixed multiple of its negative
gradient gives a global smooth inward field. Compactness and the scalar barrier theorem
give a common time interval on which straight displacements along the field send every
point of the closure into the domain. No connectedness assumption is used.
-/

set_option autoImplicit false

open Set Filter Topology

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The domain defined by a continuous strict inequality is open. -/
theorem boundaryDomain_isOpen {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : Continuous ρ) (hUρ : U = {x | ρ x < 0}) : IsOpen U := by
  rw [hUρ]
  exact isOpen_lt hρ continuous_const

/-- Every regular zero is approached by points of the negative sublevel set. -/
theorem boundaryDomain_zero_mem_closure {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ρ x = 0) (hgrad : gradient ρ x ≠ 0) :
    x ∈ closure {y | ρ y < 0} := by
  by_contra hnot
  have hnbhd : (closure {y | ρ y < 0})ᶜ ∈ 𝓝 x :=
    isClosed_closure.isOpen_compl.mem_nhds hnot
  have hmin : IsLocalMin ρ x := by
    filter_upwards [hnbhd] with y hy
    rw [hx]
    exact le_of_not_gt fun hneg => hy (subset_closure hneg)
  apply hgrad
  simp [gradient, hmin.fderiv_eq_zero]

/-- A regular defining function identifies the closure with its nonpositive sublevel set. -/
theorem boundaryDomain_closure_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : Continuous ρ) (hUρ : U = {x | ρ x < 0})
    (hgrad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0) :
    closure U = {x | ρ x ≤ 0} := by
  subst U
  apply Subset.antisymm
  · exact closure_minimal (fun _ hx => (show ρ _ ≤ 0 from le_of_lt hx))
      (isClosed_le hρ continuous_const)
  · intro x hx
    change ρ x ≤ 0 at hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact subset_closure hlt
    · exact boundaryDomain_zero_mem_closure heq (hgrad x heq)

/-- The frontier is precisely the regular zero set of the defining function. -/
theorem boundaryDomain_frontier_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : Continuous ρ) (hUρ : U = {x | ρ x < 0})
    (hgrad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0) :
    frontier U = {x | ρ x = 0} := by
  rw [(boundaryDomain_isOpen hρ hUρ).frontier_eq,
    boundaryDomain_closure_eq hρ hUρ hgrad, hUρ]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- A bounded domain has compact closure in the finite dimensional ambient space. -/
theorem boundaryDomain_isCompact_closure {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Bornology.IsBounded U) :
    IsCompact (closure U) :=
  hU.isCompact_closure

/-- The zero set of a regular defining function for a bounded domain is compact. -/
theorem boundaryDomain_isCompact_zeroSet {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Bornology.IsBounded U) (hρ : Continuous ρ) (hUρ : U = {x | ρ x < 0})
    (hgrad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0) :
    IsCompact {x | ρ x = 0} := by
  rw [← boundaryDomain_frontier_eq hρ hUρ hgrad]
  exact hU.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- Compactness makes the squared gradient uniformly positive on the regular zero set. -/
theorem boundaryDomain_gradient_lower_bound {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Bornology.IsBounded U) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hUρ : U = {x | ρ x < 0}) (hgrad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0) :
    ∃ c > 0, ∀ x, ρ x = 0 → c ≤ ‖gradient ρ x‖ ^ 2 := by
  have hg : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hρ.continuous_fderiv (by simp))
  by_cases hne : {x | ρ x = 0}.Nonempty
  · obtain ⟨x, hx, hmin⟩ :=
      (boundaryDomain_isCompact_zeroSet hU hρ.continuous hUρ hgrad).exists_isMinOn hne
        (hg.norm.pow 2).continuousOn
    exact ⟨‖gradient ρ x‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr (hgrad x hx)),
      fun y hy => hmin hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

/-- A constant multiple of the negative gradient is a smooth field with a uniform inward
derivative on an open neighbourhood of the boundary. This construction stays smooth even
where the gradient vanishes in the interior. -/
theorem boundaryDomain_exists_inward_field {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Bornology.IsBounded U) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hUρ : U = {x | ρ x < 0}) (hgrad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0) :
    ∃ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ (⊤ : ℕ∞) ν ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ frontier U ⊆ V ∧
        ∀ x ∈ V, inner ℝ (gradient ρ x) (ν x) ≤ -1 := by
  obtain ⟨c, hc, hbound⟩ := boundaryDomain_gradient_lower_bound hU hρ hUρ hgrad
  have hg : ContDiff ℝ (⊤ : ℕ∞) (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hρ.fderiv_right (by simp))
  have hν : ContDiff ℝ (⊤ : ℕ∞) (fun x => -(2 / c) • gradient ρ x) := by
    exact hg.const_smul (-(2 / c) : ℝ)
  refine ⟨fun x => -(2 / c) • gradient ρ x, hν,
    {x | c / 2 < ‖gradient ρ x‖ ^ 2},
    isOpen_lt continuous_const (hg.continuous.norm.pow 2), ?_, ?_⟩
  · intro x hx
    have hx0 : ρ x = 0 := by
      simpa only [boundaryDomain_frontier_eq hρ.continuous hUρ hgrad, mem_ofPred_eq] using hx
    have := hbound x hx0
    change c / 2 < ‖gradient ρ x‖ ^ 2
    linarith
  · intro x hx
    change c / 2 < ‖gradient ρ x‖ ^ 2 at hx
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hratio : 1 < (2 / c) * ‖gradient ρ x‖ ^ 2 := by
      rw [div_mul_eq_mul_div]
      apply (lt_div_iff₀ hc).2
      nlinarith
    nlinarith

/-- Any continuous field with strictly inward derivative on the boundary pushes the
whole compact closure into the domain for a common positive interval of times. -/
theorem boundaryDomain_uniform_inward_time {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Bornology.IsBounded U) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hUρ : U = {x | ρ x < 0}) (hgrad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hν : Continuous ν)
    (hin : ∀ x ∈ frontier U, inner ℝ (gradient ρ x) (ν x) < 0) :
    ∃ (δ : ℝ), 0 < δ ∧
      ∀ x ∈ closure U, ∀ t : ℝ, 0 < t → t ≤ δ → x + t • ν x ∈ U := by
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun z => ρ (z.2 + z.1 • ν z.2)
  let D : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z => inner ℝ (gradient ρ (z.2 + z.1 • ν z.2)) (ν z.2)
  have hg : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hρ.continuous_fderiv (by simp))
  have hF : Continuous F :=
    hρ.continuous.comp (continuous_snd.add (continuous_fst.smul (hν.comp continuous_snd)))
  have hD : Continuous D :=
    (hg.comp (continuous_snd.add (continuous_fst.smul (hν.comp continuous_snd)))).inner
      (hν.comp continuous_snd)
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ closure U,
      F (t, x) < 0 ∨ D (t, x) < 0 := by
    apply hU.isCompact_closure.eventually_forall_of_forall_eventually
    intro x hx
    have hxle : ρ x ≤ 0 := by
      simpa only [boundaryDomain_closure_eq hρ.continuous hUρ hgrad, mem_ofPred_eq] using hx
    rcases lt_or_eq_of_le hxle with hxlt | hxeq
    · have hfx : F (0, x) < 0 := by simpa [F] using hxlt
      filter_upwards [hF.continuousAt.eventually_lt continuousAt_const hfx] with z hz
      exact Or.inl hz
    · have hxfr : x ∈ frontier U := by
        simpa only [boundaryDomain_frontier_eq hρ.continuous hUρ hgrad, mem_ofPred_eq]
          using hxeq
      have hdx : D (0, x) < 0 := by simpa [D] using hin x hxfr
      filter_upwards [hD.continuousAt.eventually_lt continuousAt_const hdx] with z hz
      exact Or.inr hz
  obtain ⟨ε, hε, hεprop⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨ε / 4, by positivity, ?_⟩
  intro x hx t ht htδ
  have hder (s : ℝ) : HasDerivAt (fun r => F (r, x)) (D (s, x)) s := by
    have hline : HasDerivAt (fun r : ℝ => x + r • ν x) (ν x) s := by
      simpa using ((hasDerivAt_id s).smul_const (ν x)).const_add x
    have hchain := ((hρ.differentiable (by simp)) (x + s • ν x)).hasFDerivAt.comp_hasDerivAt
      s hline
    simpa only [F, D, Function.comp_def, inner_gradient_left] using hchain
  have hprop (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (ε / 2)) :
      F (s, x) < 0 ∨ D (s, x) < 0 := by
    apply hεprop (show s ∈ Metric.ball (0 : ℝ) ε from ?_) x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2]
  have hzero : F (0, x) ≤ 0 := by
    have hxle : ρ x ≤ 0 := by
      simpa only [boundaryDomain_closure_eq hρ.continuous hUρ hgrad, mem_ofPred_eq] using hx
    simpa [F] using hxle
  have hnonpos : ∀ s ∈ Icc (0 : ℝ) (ε / 2), F (s, x) ≤ 0 := by
    apply image_le_of_deriv_right_lt_deriv_boundary
      (f := fun s => F (s, x)) (f' := fun s => D (s, x))
      (B := fun _ => 0) (B' := fun _ => 0)
      (hF.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun s _ => (hder s).hasDerivWithinAt) hzero (fun s => hasDerivAt_const s 0)
    intro s hs hsz
    rcases hprop s ⟨hs.1, hs.2.le⟩ with hlt | hlt
    · exact (not_lt_of_ge (le_of_eq hsz.symm) hlt).elim
    · exact hlt
  have htε : t < ε / 2 := by linarith
  have htle : F (t, x) ≤ 0 := hnonpos t ⟨ht.le, htε.le⟩
  have htlt : F (t, x) < 0 := by
    rcases lt_or_eq_of_le htle with hlt | heq
    · exact hlt
    · have hmax : IsLocalMax (fun s => F (s, x)) t := by
        filter_upwards [Icc_mem_nhds ht htε] with s hs
        exact (hnonpos s hs).trans_eq heq.symm
      have hDz : D (t, x) = 0 := hmax.hasDerivAt_eq_zero (hder t)
      rcases hprop t ⟨ht.le, htε.le⟩ with hlt | hlt
      · exact hlt
      · exact (lt_irrefl (0 : ℝ) (hDz ▸ hlt)).elim
  simpa only [hUρ, mem_ofPred_eq, F] using htlt

/-- The regular bounded domain admits a global smooth inward field and a common
time interval on which its straight displacements send the closure into the interior. -/
theorem boundaryDomain_exists_uniform_inward_field {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Bornology.IsBounded U) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hUρ : U = {x | ρ x < 0}) (hgrad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0) :
    ∃ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ (⊤ : ℕ∞) ν ∧
      (∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ frontier U ⊆ V ∧
        ∀ x ∈ V, inner ℝ (gradient ρ x) (ν x) ≤ -1) ∧
      ∃ (δ : ℝ), 0 < δ ∧
        ∀ x ∈ closure U, ∀ t : ℝ, 0 < t → t ≤ δ → x + t • ν x ∈ U := by
  obtain ⟨ν, hν, V, hV, hUV, hin⟩ := boundaryDomain_exists_inward_field hU hρ hUρ hgrad
  refine ⟨ν, hν, ⟨V, hV, hUV, hin⟩, ?_⟩
  apply boundaryDomain_uniform_inward_time hU hρ hUρ hgrad hν.continuous
  intro x hx
  exact lt_of_le_of_lt (hin x (hUV hx)) (by norm_num)

/-- Nearby points of the closure admit uniformly short polygonal connections whose
only possible boundary points are their two endpoints. This gives a qualitative modulus
of short connections, without a linear length bound. -/
theorem boundaryDomain_short_polygonal_connections_with_endpoints {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Bornology.IsBounded U) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hUρ : U = {x | ρ x < 0}) (hgrad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y < δ →
      ∃ a b : EuclideanSpace ℝ (Fin n),
        segment ℝ x a ⊆ insert x U ∧ segment ℝ a b ⊆ U ∧
        segment ℝ b y ⊆ insert y U ∧ dist x a + dist a b + dist b y < ε := by
  obtain ⟨ν, hν, _, δ₀, hδ₀, hpush⟩ :=
    boundaryDomain_exists_uniform_inward_field hU hρ hUρ hgrad
  obtain ⟨M, hM⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hν.continuous.continuousOn
  let C : ℝ := max M 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let t : ℝ := min δ₀ (ε / (4 * C))
  have ht : 0 < t := lt_min hδ₀ (div_pos hε (mul_pos (by norm_num) hC))
  have htδ : t ≤ δ₀ := min_le_left _ _
  have htε : t * C ≤ ε / 4 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hC)).mp
      (min_le_right δ₀ (ε / (4 * C)))
    change t * (4 * C) ≤ ε at h
    nlinarith
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x + t • ν x
  have hΦ : Continuous Φ := continuous_id.add (hν.continuous.const_smul t)
  have hstep (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closure U) :
      dist x (Φ x) ≤ ε / 4 := by
    rw [dist_comm, dist_eq_norm]
    change ‖x + t • ν x - x‖ ≤ ε / 4
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 1)) ht.le).trans htε
  have hΦU : Φ '' closure U ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hpush x hx t ht htδ
  obtain ⟨r, hr, hrU⟩ := (hU.isCompact_closure.image hΦ).exists_thickening_subset_open
    (boundaryDomain_isOpen hρ.continuous hUρ) hΦU
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hU.isCompact_closure.uniformContinuousOn_of_continuous hΦ.continuousOn)
    (min r (ε / 4)) (lt_min hr (by positivity))
  have hseg (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closure U) :
      segment ℝ x (Φ x) ⊆ insert x U := by
    rw [segment_eq_image']
    rintro _ ⟨s, hs, rfl⟩
    change x + s • (x + t • ν x - x) ∈ insert x U
    rw [add_sub_cancel_left, smul_smul]
    rcases eq_or_lt_of_le hs.1 with hs0 | hspos
    · simpa only [← hs0, zero_mul, zero_smul, add_zero] using (mem_insert x U)
    · apply mem_insert_of_mem
      apply hpush x hx (s * t) (mul_pos hspos ht)
      calc
        s * t ≤ 1 * t := mul_le_mul_of_nonneg_right hs.2 ht.le
        _ ≤ δ₀ := by simpa only [one_mul] using htδ
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  have hclose := hnear x hx y hy hxy
  have hclose_r : dist (Φ x) (Φ y) < r := lt_of_lt_of_le hclose (min_le_left _ _)
  have hclose_ε : dist (Φ x) (Φ y) < ε / 4 := lt_of_lt_of_le hclose (min_le_right _ _)
  refine ⟨Φ x, Φ y, hseg x hx, ?_, ?_, ?_⟩
  · have hball : segment ℝ (Φ x) (Φ y) ⊆ Metric.ball (Φ x) r :=
      (convex_ball (Φ x) r).segment_subset (Metric.mem_ball_self hr)
        (by simpa only [Metric.mem_ball, dist_comm] using hclose_r)
    exact hball.trans ((Metric.ball_subset_thickening
      (show Φ x ∈ Φ '' closure U from ⟨x, hx, rfl⟩) r).trans hrU)
  · simpa only [segment_symm] using hseg y hy
  · have hxstep := hstep x hx
    have hystep : dist (Φ y) y ≤ ε / 4 := by simpa only [dist_comm] using hstep y hy
    linarith

/-- Uniformly nearby points in the closure are joined by three segments in the closure
whose total Euclidean length is as small as prescribed. -/
theorem boundaryDomain_short_polygonal_connections {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Bornology.IsBounded U) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hUρ : U = {x | ρ x < 0}) (hgrad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y < δ →
      ∃ a b : EuclideanSpace ℝ (Fin n),
        segment ℝ x a ⊆ closure U ∧ segment ℝ a b ⊆ U ∧
        segment ℝ b y ⊆ closure U ∧ dist x a + dist a b + dist b y < ε := by
  obtain ⟨δ, hδ, hconnect⟩ :=
    boundaryDomain_short_polygonal_connections_with_endpoints hU hρ hUρ hgrad hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, b, hxa, hab, hby, hlen⟩ := hconnect x hx y hy hxy
  exact ⟨a, b, hxa.trans (insert_subset_iff.mpr ⟨hx, subset_closure⟩), hab,
    hby.trans (insert_subset_iff.mpr ⟨hy, subset_closure⟩), hlen⟩

/-- When the two endpoints are interior, the short polygonal connections stay entirely
inside the domain, with the same uniform form of length control. -/
theorem boundaryDomain_short_polygonal_connections_interior {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Bornology.IsBounded U) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hUρ : U = {x | ρ x < 0}) (hgrad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ U, ∀ y ∈ U, dist x y < δ →
      ∃ a b : EuclideanSpace ℝ (Fin n),
        segment ℝ x a ⊆ U ∧ segment ℝ a b ⊆ U ∧
        segment ℝ b y ⊆ U ∧ dist x a + dist a b + dist b y < ε := by
  obtain ⟨δ, hδ, hconnect⟩ :=
    boundaryDomain_short_polygonal_connections_with_endpoints hU hρ hUρ hgrad hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, b, hxa, hab, hby, hlen⟩ :=
    hconnect x (subset_closure hx) y (subset_closure hy) hxy
  exact ⟨a, b, hxa.trans (insert_subset_iff.mpr ⟨hx, Subset.rfl⟩), hab,
    hby.trans (insert_subset_iff.mpr ⟨hy, Subset.rfl⟩), hlen⟩

end PDEBase.HamiltonJacobi

end
