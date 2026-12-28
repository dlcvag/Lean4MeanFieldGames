/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.KernelMollify

/-!
# Lemma 4.1: the distributional kernel of `TD²`

On a connected open `Ω`, a locally integrable function with `TD²u = 0` in distributions is a.e. a
polynomial `α/2 (x² + y²) + βx + γy + δ` (`lem:dense_distributional_kernel`, line 778 of
`main_lipschitz_final.tex`).

On each small ball `u` is such a polynomial (`exists_ae_eq_kernelPoly_ball`). Two of them that
agree a.e. on an open set have the same coefficients, so the set where `u` is locally the
polynomial with given coefficients is open, these sets are disjoint and cover `Ω`, and as `Ω` is
connected one of them is all of `Ω`. This is where the paper uses connectedness.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Topology Metric

theorem continuous_kernelPoly (α β γ δ : ℝ) : Continuous (kernelPoly α β γ δ) := by
  unfold kernelPoly; fun_prop

theorem dx_affine_fst (a b : ℝ) (p : ℝ × ℝ) : dx (fun q => a * q.1 + b) p = a := by
  refine dx_eq (by fun_prop) ?_
  exact (((hasDerivAt_id p.1).const_mul a).add_const b).congr_deriv (by simp)

theorem dy_affine_snd (a b : ℝ) (p : ℝ × ℝ) : dy (fun q => a * q.2 + b) p = a := by
  refine dy_eq (by fun_prop) ?_
  exact (((hasDerivAt_id p.2).const_mul a).add_const b).congr_deriv (by simp)

/-- Two polynomials `α/2 (x² + y²) + βx + γy + δ` equal on a nonempty open set have the same
coefficients. -/
theorem kernelPoly_coeff_eq {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    {a b c d a' b' c' d' : ℝ} (h : EqOn (kernelPoly a b c d) (kernelPoly a' b' c' d') U) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨q₀, hq₀⟩ := hne
  have E1 : EqOn (fun q => a * q.1 + b) (fun q => a' * q.1 + b') U := fun q hq => by
    have := eqOn_dx hU h hq
    rwa [dx_kernelPoly, dx_kernelPoly] at this
  have E2 : EqOn (fun q => a * q.2 + c) (fun q => a' * q.2 + c') U := fun q hq => by
    have := eqOn_dy hU h hq
    rwa [dy_kernelPoly, dy_kernelPoly] at this
  have ha : a = a' := by
    have := eqOn_dx hU E1 hq₀
    rwa [dx_affine_fst, dx_affine_fst] at this
  subst ha
  have hb : b = b' := by have := E1 hq₀; simp only at this; linarith
  have hc : c = c' := by have := E2 hq₀; simp only at this; linarith
  subst hb hc
  have := h hq₀
  simp only [kernelPoly] at this
  exact ⟨rfl, rfl, rfl, by linarith⟩

/-- A function that vanishes near `p` has partial derivatives that vanish near `p`. -/
theorem eventuallyEq_zero_dx_dy {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] 0) :
    dx f =ᶠ[𝓝 p] 0 ∧ dy f =ᶠ[𝓝 p] 0 := by
  constructor <;>
  · refine h.eventuallyEq_nhds.mono fun q hq => ?_
    simp [dx, dy, hq.fderiv_eq]

/-- The second derivatives of `φ` that enter `TD²` vanish off `tsupport φ`. -/
theorem second_eq_zero_of_notMem_tsupport {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∉ tsupport φ) :
    dx (dy φ) p = 0 ∧ dx (dx φ) p = 0 ∧ dy (dy φ) p = 0 := by
  have h0 : φ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hp
  obtain ⟨hx, hy⟩ := eventuallyEq_zero_dx_dy h0
  exact ⟨(eventuallyEq_zero_dx_dy hy).1.eq_of_nhds, (eventuallyEq_zero_dx_dy hx).1.eq_of_nhds,
    (eventuallyEq_zero_dx_dy hy).2.eq_of_nhds⟩

/-- `TD²u = 0` in distributions on `Ω` gives it on every measurable `V ⊆ Ω`. -/
theorem TD2VanishesOn.mono {Ω V : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} (h : TD2VanishesOn Ω u)
    (hΩ : MeasurableSet Ω) (hVΩ : V ⊆ Ω) : TD2VanishesOn V u := by
  intro φ hφ
  have hφΩ : IsTestFn Ω φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVΩ⟩
  have hoff : ∀ p ∈ Ω \ V, p ∉ tsupport φ := fun p hp hs => hp.2 (hφ.2.2 hs)
  obtain ⟨h1, h2⟩ := h φ hφΩ
  constructor
  · rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hVΩ fun p hp => by
      rw [(second_eq_zero_of_notMem_tsupport (hoff p hp)).1, mul_zero]]
    exact h1
  · rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hVΩ fun p hp => by
      obtain ⟨-, e2, e3⟩ := second_eq_zero_of_notMem_tsupport (hoff p hp)
      rw [e2, e3, sub_zero, mul_zero]]
    exact h2

/-- Lemma 4.1 for `u ∈ L¹_loc(Ω)`: the proof uses no derivative of `u`, and integrability only
on small balls. -/
theorem exists_ae_eq_kernelPoly_loc {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {u : ℝ × ℝ → ℝ} (hloc : LocallyIntegrableOn u Ω) (h : TD2VanishesOn Ω u) :
    ∃ α β γ δ : ℝ, u =ᵐ[volume.restrict Ω] kernelPoly α β γ δ := by
  -- the set of points near which `u` is the polynomial with coefficients `k`
  let A : ℝ × ℝ × ℝ × ℝ → Set (ℝ × ℝ) := fun k =>
    {x | ∃ r > 0, u =ᵐ[volume.restrict (ball x r)] kernelPoly k.1 k.2.1 k.2.2.1 k.2.2.2}
  have hAopen : ∀ k, IsOpen (A k) := by
    intro k
    rw [Metric.isOpen_iff]
    rintro x ⟨r, hr, hx⟩
    refine ⟨r, hr, fun y hy => ⟨r - dist y x, by rw [mem_ball] at hy; linarith, ?_⟩⟩
    exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by linarith)) hx
  have hdisj : ∀ k k', k ≠ k' → Disjoint (A k) (A k') := by
    intro k k' hne
    rw [Set.disjoint_left]
    rintro x ⟨r, hr, h1⟩ ⟨r', hr', h2⟩
    have e1 := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left r r')) h1
    have e2 := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_right r r')) h2
    have heq := Measure.eqOn_open_of_ae_eq
      (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm e1) e2) isOpen_ball
      (continuous_kernelPoly _ _ _ _).continuousOn (continuous_kernelPoly _ _ _ _).continuousOn
    obtain ⟨h1', h2', h3', h4'⟩ :=
      kernelPoly_coeff_eq isOpen_ball ⟨x, mem_ball_self (lt_min hr hr')⟩ heq
    exact hne (Prod.ext h1' (Prod.ext h2' (Prod.ext h3' h4')))
  have hcover : Ω ⊆ ⋃ k, A k := by
    intro x hx
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
    have hVΩ : ball x (ε / 2) ⊆ Ω := (ball_subset_ball (by linarith)).trans hεΩ
    have hVint : IntegrableOn u (ball x (ε / 2)) :=
      (hloc.integrableOn_compact_subset
        ((closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hεΩ)
        (isCompact_closedBall x (ε / 2))).mono_set ball_subset_closedBall
    obtain ⟨α, β, γ, δ, hp⟩ := exists_ae_eq_kernelPoly_ball isOpen_ball hVint
      (h.mono hΩ.measurableSet hVΩ) (c := x) (r := ε / 4) (by positivity)
      (ball_subset_ball (by linarith))
    exact mem_iUnion.mpr ⟨(α, β, γ, δ), ε / 4, by positivity, hp⟩
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hcover hx₀)
  -- by connectedness, `u` is the polynomial `k₀` near every point of `Ω`
  have hsub : Ω ⊆ A k₀ := by
    have hV : IsOpen (⋃ k ∈ {k | k ≠ k₀}, A k) := isOpen_biUnion fun k _ => hAopen k
    refine hc.isPreconnected.subset_left_of_subset_union (hAopen k₀) hV ?_ ?_ ⟨x₀, hx₀, hk₀⟩
    · exact disjoint_iUnion₂_right.mpr fun k hk => hdisj k₀ k (Ne.symm hk)
    · intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover hx)
      by_cases hkk : k = k₀
      · exact Or.inl (hkk ▸ hk)
      · exact Or.inr (mem_iUnion₂.mpr ⟨k, hkk, hk⟩)
  refine ⟨k₀.1, k₀.2.1, k₀.2.2.1, k₀.2.2.2, ?_⟩
  -- from neighbourhoods to `Ω`, through a countable subcover
  choose r hr hae using fun x : Ω => hsub x.2
  obtain ⟨T, hT, hTU⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : Ω => ball (x : ℝ × ℝ) (r x))
    (fun x => isOpen_ball)
  have hΩT : Ω ⊆ ⋃ x ∈ T, ball (x : ℝ × ℝ) (r x) := by
    rw [hTU]
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  refine ae_restrict_of_ae_restrict_of_subset hΩT ?_
  exact (ae_restrict_biUnion_iff _ hT _).mpr fun x _ => hae x

/-- Lemma 4.1 for `u ∈ L¹(Ω)`. -/
theorem exists_ae_eq_kernelPoly {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {u : ℝ × ℝ → ℝ} (hint : IntegrableOn u Ω) (h : TD2VanishesOn Ω u) :
    ∃ α β γ δ : ℝ, u =ᵐ[volume.restrict Ω] kernelPoly α β γ δ :=
  exists_ae_eq_kernelPoly_loc hΩ hc hint.locallyIntegrableOn h

/-- **Lemma 4.1** (`lem:dense_distributional_kernel`, line 778). On a connected open `Ω`, a
function of `W^{1,1}(Ω)` with `TD²u = 0` in distributions is a.e. a polynomial
`α/2 (x² + y²) + βx + γy + δ`. -/
theorem eq_kernelPoly_of_TD2VanishesOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {u : ℝ × ℝ → ℝ} (hu : MemW11 Ω u) (h : TD2VanishesOn Ω u) :
    ∃ α β γ δ : ℝ, u =ᵐ[volume.restrict Ω] kernelPoly α β γ δ :=
  exists_ae_eq_kernelPoly hΩ hc hu.1 h

/-- **Lemma 4.1** as revised on 21 December 2026 (`lem:dense_distributional_kernel`, lines
781–792 of the revision): on a connected open `Ω`, a function `u ∈ L¹_loc(Ω)` with `TD²u = 0` in
distributions is a.e. a polynomial `α/2 (x² + y²) + βx + γy + δ`. -/
theorem eq_kernelPoly_of_TD2VanishesOn_loc {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hc : IsConnected Ω) {u : ℝ × ℝ → ℝ} (hu : LocallyIntegrableOn u Ω)
    (h : TD2VanishesOn Ω u) :
    ∃ α β γ δ : ℝ, u =ᵐ[volume.restrict Ω] kernelPoly α β γ δ :=
  exists_ae_eq_kernelPoly_loc hΩ hc hu h

end CrowdCollision
