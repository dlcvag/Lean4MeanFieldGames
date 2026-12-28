/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian
import PDEBase.HamiltonJacobi.ConvexSubsolutions
import PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime
import PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex

/-!
# Continuity, inf-sup formula and convexity of the almost periodic `H̄`

This file proves, for Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-almostperiodic.tex`, lines 587–745), Theorem 5.15 (continuity of `H̄`), Theorem 5.17
(the large-time average), Theorem 5.18
(the inf-sup formula for convex `H`), Corollary 5.19 (the almost everywhere formula), Theorem 5.20
(convexity of `H̄`) and Corollary 5.21 (evenness of `H̄`).

## Proof outline (the book's)

* Continuity: an approximate corrector of `H̄(p)` is a subsolution at `q` of a slightly higher
  level, since `H` is uniformly continuous on `ℝⁿ × B(0, R)` and coercivity bounds its gradients.
* The inf-sup formula: a `C¹` bounded uniformly continuous `φ` with `H(y, p + Dφ) ≤ c` is a
  viscosity subsolution, so `H̄(p) ≤ c`. Conversely a bounded Lipschitz subsolution is mollified,
  and Jensen's inequality (`convexOn_map_gradient_mollify_modulus_le`) keeps the level up to a
  modulus of continuity of `H` in `y`.
* Large time: an approximate corrector `v` gives the sub- and supersolutions
  `v(y) - (H̄(p) ± δ) t ∓ ‖v‖∞` of the Cauchy problem, and the comparison principle for a separated
  Lipschitz function (`viscosity_comparison_of_static_lipschitz_supersolution`) bounds `w`.
* The almost everywhere formula is Theorem 2.32 (`isStaticViscositySubsolution_iff_ae_of_convex`)
  with Theorem 5.13.
* Convexity is the convex combination of two almost optimal test functions, and evenness is the
  substitution `φ ↦ -φ`.

## Main declarations

* `IsAlmostPeriodicCoerciveHamiltonian.continuous_almostPeriodicEffectiveHamiltonian`
* `IsAlmostPeriodicCoerciveHamiltonian.tendstoUniformly_almostPeriodicEffectiveHamiltonian`
* `IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_contDiff`
* `IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_ae`
* `IsAlmostPeriodicCoerciveHamiltonian.convexOn_almostPeriodicEffectiveHamiltonian`
* `IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_neg` -/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Lp AnalysisBase.Sobolev
open scoped NNReal Convolution RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Preliminaries on `H` -/

private lemma continuous_uncurry_ap {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) : Continuous (Function.uncurry H) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, p⟩
  have hopen : IsOpen ((Set.univ : Set (Eu n)) ×ˢ Metric.ball (0 : Eu n) (‖p‖ + 1)) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hmem : (x, p) ∈ (Set.univ : Set (Eu n)) ×ˢ Metric.ball (0 : Eu n) (‖p‖ + 1) :=
    ⟨Set.mem_univ _, by simp [Metric.mem_ball, dist_zero_right]⟩
  exact (hH.uniformContinuousOn_ball (‖p‖ + 1)).continuousOn.continuousAt (hopen.mem_nhds hmem)

/-- The modulus of continuity of `H` in `y`, uniform in `y` and in `q` in a ball, shifted by `p`. -/
private lemma exists_modulus_ap {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : Eu n) (K ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ x y q : Eu n, ‖y‖ ≤ r → ‖q‖ ≤ K →
      |H (x - y) (p + q) - H x (p + q)| ≤ ε := by
  have huc := hH.uniformContinuousOn_ball (K + ‖p‖ + 1)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ / 2, half_pos hδ, fun x y q hy hq => ?_⟩
  have hqm : p + q ∈ ball (0 : Eu n) (K + ‖p‖ + 1) := by
    rw [mem_ball_zero_iff]
    have := norm_add_le p q
    linarith
  have hd : dist (x - y, p + q) (x, p + q) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    have : x - y - x = -y := by abel
    rw [this, norm_neg]
    linarith
  have := h (x - y, p + q) ⟨mem_univ _, hqm⟩ (x, p + q) ⟨mem_univ _, hqm⟩ hd
  rw [Real.dist_eq] at this
  exact this.le

/-- Theorem 2.32 for the cell Hamiltonian `q ↦ H(y, p + q) - c`, with `λ = 0`: a Lipschitz `v`
is a viscosity subsolution of `H(y, p + Dv) ≤ c` iff it is one almost everywhere. -/
private lemma isSubsolution_iff_ae_ap {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ univ (H y)) (p : Eu n)
    (c : ℝ) {K : ℝ≥0} {v : Eu n → ℝ} (hv : LipschitzWith K v) :
    IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v ↔
      ∀ᵐ y ∂volume, H y (p + gradient v y) - c ≤ 0 := by
  have hbdd : ∀ R > 0, ∃ M, ∀ x (q : Eu n), ‖q‖ < R → |H x (p + q) - c| ≤ M := by
    intro R _
    obtain ⟨B, hB⟩ := hH.exists_bound (R + ‖p‖)
    refine ⟨B + |c|, fun x q hq => ?_⟩
    have h1 := abs_le.1 (hB x (p + q) (by have := norm_add_le p q; linarith))
    have h3 := neg_abs_le c
    have h4 := le_abs_self c
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have huc : ∀ R > 0, UniformContinuousOn (Function.uncurry fun (x : Eu n) (q : Eu n) =>
      H x (p + q) - c) (Set.univ ×ˢ Metric.ball (0 : Eu n) R) := by
    intro R _
    have hshift : UniformContinuous (fun z : Eu n × Eu n => (z.1, p + z.2)) :=
      uniformContinuous_fst.prodMk (uniformContinuous_const.add uniformContinuous_snd)
    have hcomp : UniformContinuousOn (fun z : Eu n × Eu n => H z.1 (p + z.2))
        (Set.univ ×ˢ Metric.ball (0 : Eu n) R) := by
      refine (hH.uniformContinuousOn_ball (R + ‖p‖)).comp hshift.uniformContinuousOn ?_
      rintro ⟨y, q⟩ ⟨-, hq⟩
      refine ⟨trivial, ?_⟩
      rw [mem_ball_zero_iff] at hq ⊢
      have := norm_add_le p q
      simp only at hq ⊢
      linarith
    exact (uniformContinuous_id.sub uniformContinuous_const).comp_uniformContinuousOn hcomp
  have key := isStaticViscositySubsolution_iff_ae_of_convex (K := K) (lam := 0)
    (H := fun x q => H x (p + q) - c) (u := v) hbdd huc
    (fun x => convexOn_shift (hconv x) p c) hv
  simpa using key

/-! ### Theorem 5.15: continuity -/

/-- The key estimate of Theorem 5.15 (Tran, `chapter-almostperiodic.tex`, proof lines 594–613):
an approximate corrector at `p` is a subsolution at a nearby `q` of a slightly higher level. The
gradients of the corrector are bounded by coercivity, uniformly for `‖p‖ ≤ ‖p₀‖ + 1`, and `H` is
uniformly continuous on `ℝⁿ × B(0, R)`. -/
private lemma effective_le_add_of_near {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p₀ : Eu n) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ p q : Eu n, ‖p‖ ≤ ‖p₀‖ + 1 → ‖q - p‖ < η →
      almostPeriodicEffectiveHamiltonian hH q ≤ almostPeriodicEffectiveHamiltonian hH p + ε := by
  obtain ⟨B, hB⟩ := hH.exists_bound (‖p₀‖ + 1)
  have hbound : ∀ p : Eu n, ‖p‖ ≤ ‖p₀‖ + 1 → almostPeriodicEffectiveHamiltonian hH p ≤ B :=
    fun p hp =>
      (hH.almostPeriodicEffectiveHamiltonian_rough_bounds p).2.trans
        (ciSup_le fun y => (abs_le.1 (hB y p hp)).2)
  obtain ⟨R₀, hR₀⟩ := hH.coercive (B + 2)
  have hR₁ : ∀ y r : Eu n, max R₀ 0 ≤ ‖r‖ → B + 2 ≤ H y r :=
    fun y r hr => hR₀ y r ((le_max_left _ _).trans hr)
  have huc := hH.uniformContinuousOn_ball (max R₀ 0 + 2)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ one_pos, fun p q hp hpq => ?_⟩
  set δ' : ℝ := min (ε / 2) 1 with hδ'_def
  have hδ'pos : 0 < δ' := lt_min (half_pos hε) one_pos
  obtain ⟨w, hwb, hwu, hsub, -⟩ :=
    hH.exists_almostPeriodicApproxCorrector p hδ'pos
  have hsub' : IsStaticViscositySubsolution Set.univ
      (fun y _ z => H y (q + z) -
        (almostPeriodicEffectiveHamiltonian hH p + δ' + ε / 2)) w := by
    intro y _ z hz
    rw [frechetSuperdiffWithin_univ] at hz
    have h1 : H y (p + z) - (almostPeriodicEffectiveHamiltonian hH p + δ') ≤ 0 :=
      hsub y trivial z (by rw [frechetSuperdiffWithin_univ]; exact hz)
    have hpz : ‖p + z‖ < max R₀ 0 := by
      by_contra hcon
      push Not at hcon
      have h2 := hR₁ y (p + z) hcon
      have h3 := hbound p hp
      have h4 : δ' ≤ 1 := min_le_right _ _
      linarith
    have hqz : ‖q + z‖ < max R₀ 0 + 2 := by
      have : q + z = (q - p) + (p + z) := by abel
      rw [this]
      have h5 := norm_add_le (q - p) (p + z)
      have h6 : min δ 1 ≤ 1 := min_le_right _ _
      linarith
    have hd : dist (y, q + z) (y, p + z) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      have : q + z - (p + z) = q - p := by abel
      rw [this]
      exact lt_of_lt_of_le hpq (min_le_left _ _)
    have h7 := hδ' (y, q + z) ⟨mem_univ _, by rwa [mem_ball_zero_iff]⟩
      (y, p + z) ⟨mem_univ _, by rw [mem_ball_zero_iff]; linarith⟩ hd
    rw [Real.dist_eq] at h7
    have h8 := (abs_lt.1 h7).2
    simp only [Function.uncurry_apply_pair] at h8
    change H y (q + z) - _ ≤ 0
    linarith
  have hle := (hH.isGLB_almostPeriodicEffectiveHamiltonian q).1 ⟨w, hwb, hwu, hsub'⟩
  have h9 : δ' ≤ ε / 2 := min_le_left _ _
  linarith

/-- **Theorem 5.15** (Tran, `thm: AP  H bar continuous`, `chapter-almostperiodic.tex`, statement
lines 587–591, proof lines 593–613): under the standing assumptions of Chapter 5, the almost
periodic effective Hamiltonian `H̄` is continuous on `ℝⁿ`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.continuous_almostPeriodicEffectiveHamiltonian
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) :
    Continuous (almostPeriodicEffectiveHamiltonian hH) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨η, hη, h⟩ := effective_le_add_of_near hH p₀ (half_pos hε)
  refine ⟨min η 1, lt_min hη one_pos, fun x hx => ?_⟩
  rw [dist_eq_norm] at hx
  have hx1 : ‖x - p₀‖ < η := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : ‖x - p₀‖ < 1 := lt_of_lt_of_le hx (min_le_right _ _)
  have hxρ : ‖x‖ ≤ ‖p₀‖ + 1 := by
    have : x = (x - p₀) + p₀ := by abel
    have h5 := norm_add_le (x - p₀) p₀
    rw [← this] at h5
    linarith
  have h1 := h p₀ x (by linarith) hx1
  have h2 := h x p₀ hxρ (by rwa [norm_sub_rev])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Theorem 5.17: the large-time average -/

private lemma uniformContinuousOn_shift_ap {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : Eu n) :
    ∀ R > 0, UniformContinuousOn (Function.uncurry fun y q => H y (p + q))
      (univ ×ˢ ball (0 : Eu n) R) := by
  intro R _
  have hshift : UniformContinuous (fun z : Eu n × Eu n => (z.1, p + z.2)) :=
    uniformContinuous_fst.prodMk (uniformContinuous_const.add uniformContinuous_snd)
  refine (hH.uniformContinuousOn_ball (R + ‖p‖)).comp hshift.uniformContinuousOn ?_
  rintro ⟨y, q⟩ ⟨-, hq⟩
  refine ⟨trivial, ?_⟩
  rw [mem_ball_zero_iff] at hq ⊢
  have := norm_add_le p q
  simp only at hq ⊢
  linarith

/-- The bound of the large-time average (Tran, `chapter-almostperiodic.tex`, line 650: the proof
is that of Theorem 4.12 with `δ`-approximate correctors): if `v` is a `δ`-approximate corrector at
`p`, bounded by `M`, then `|w(t, y) + H̄(p) t| ≤ δ t + 2 M` for every `t ≥ 0`. -/
private lemma abs_add_effective_mul_le_ap {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : Eu n) {w : ℝ × Eu n → ℝ}
    (hw : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm q)) w)
    (hw_cont : ∀ T, ContinuousOn w (Icc 0 T ×ˢ univ))
    (hw_bdd : ∀ T, Bornology.IsBounded (w '' (Icc 0 T ×ˢ univ)))
    (hw0 : ∀ y, w (0, y) = 0) {δ : ℝ} {v : Eu n → ℝ}
    (hv : IsAlmostPeriodicApproxCorrector H p (almostPeriodicEffectiveHamiltonian hH p) δ v)
    {M : ℝ} (hM : ∀ y, |v y| ≤ M) :
    ∀ t, 0 ≤ t → ∀ y, |w (t, y) + almostPeriodicEffectiveHamiltonian hH p * t| ≤ δ * t + 2 * M := by
  intro t ht y
  obtain ⟨hvb, hvu, hvsub, hvsup⟩ := hv
  obtain ⟨L, hL⟩ := hH.exists_lipschitz_of_subsolution p _ hvu.continuous hvsub
  have hT : 0 < t + 1 := by linarith
  have htT : t ∈ Ico 0 (t + 1) := ⟨ht, by linarith⟩
  have hsub : IsViscositySubsolution (Ioo 0 (t + 1))
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm q)) w :=
    isViscositySubsolution_mono isOpen_Ioo Ioo_subset_Ioi_self hw.1
  have hsup : IsViscositySupersolution (Ioo 0 (t + 1))
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm q)) w :=
    isViscositySupersolution_mono isOpen_Ioo Ioo_subset_Ioi_self hw.2
  have hM' : ∀ x, -M ≤ v x ∧ v x ≤ M := fun x => abs_le.mp (hM x)
  have hup := viscosity_comparison_of_static_lipschitz_supersolution (C := M) hT
    (uniformContinuousOn_shift_ap hH p) (hw_cont (t + 1)) (hw_bdd (t + 1)) hvb hL hsub hvsup
    (fun x => by rw [hw0 x]; linarith only [(hM' x).1]) t htT y
  have hlow := viscosity_comparison_of_static_lipschitz_subsolution (C := M) hT
    (uniformContinuousOn_shift_ap hH p) (hw_cont (t + 1)) (hw_bdd (t + 1)) hvb hL hsup hvsub
    (fun x => by rw [hw0 x]; linarith only [(hM' x).2]) t htT y
  rw [abs_le]
  constructor <;> nlinarith only [hup, hlow, hM' y]

/-- **Theorem 5.17, large-time average** (Tran, `thm:AP H bar large time average`,
`chapter-almostperiodic.tex`, lines 632–647; the proof is left to the reader, lines 649–650).
Under the standing assumptions of Chapter 5, fix `p ∈ ℝⁿ` and let `w` be a viscosity solution of
`w_t + H(y, p + Dw) = 0` on `(0, ∞) × ℝⁿ` with `w(0, ·) = 0`, continuous and bounded on
`[0, T] × ℝⁿ` for every `T`. Then `w(t, y) / t → -H̄(p)` as `t → ∞`, uniformly in `y ∈ ℝⁿ`.

Points of space-time are `(t, y)`. The spatial gradient of a test function is a continuous linear
functional, as in `IsViscositySolution`, and `H` is applied to the vector it represents, through
`InnerProductSpace.toDual`. The book says "the unique viscosity solution"; the statement holds for
every solution in the class above, which contains it. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.tendstoUniformly_almostPeriodicEffectiveHamiltonian
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)
    (hw_cont : ∀ T, ContinuousOn w (Icc 0 T ×ˢ univ))
    (hw_bdd : ∀ T, Bornology.IsBounded (w '' (Icc 0 T ×ˢ univ)))
    (hw0 : ∀ y, w (0, y) = 0) :
    TendstoUniformly (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) => w (t, y) / t)
      (fun _ => -almostPeriodicEffectiveHamiltonian hH p) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨v, hv⟩ := hH.exists_almostPeriodicApproxCorrector p (half_pos hε)
  obtain ⟨M, hM⟩ := hv.1.subset_closedBall (0 : ℝ)
  have hM' : ∀ y, |v y| ≤ M := fun y => by
    have := hM ⟨y, rfl⟩
    simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using this
  have hbound := abs_add_effective_mul_le_ap hH p hw hw_cont hw_bdd hw0 hv hM'
  filter_upwards [eventually_gt_atTop (max 1 (4 * M / ε))] with t ht y
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht0 : 0 < t := by linarith
  have ht2 : 4 * M / ε < t := lt_of_le_of_lt (le_max_right _ _) ht
  have h := hbound t ht0.le y
  have h2 : 4 * M < ε * t := by
    rw [div_lt_iff₀ hε] at ht2
    linarith only [ht2]
  rw [Real.dist_eq]
  have : -almostPeriodicEffectiveHamiltonian hH p - w (t, y) / t =
      -(w (t, y) + almostPeriodicEffectiveHamiltonian hH p * t) / t := by
    field_simp
    ring
  rw [this, abs_div, abs_neg, abs_of_pos ht0, div_lt_iff₀ ht0]
  nlinarith only [h, h2]

/-! ### The `≤` half of Theorem 5.18 -/

/-- A `C¹` bounded uniformly continuous `φ` with `H(y, p + Dφ(y)) ≤ c` gives `H̄(p) ≤ c`: it is a
classical, hence viscosity, subsolution, and Theorem 5.13 applies. -/
private lemma almostPeriodicEffectiveHamiltonian_le_of_contDiff {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : Eu n) {φ : Eu n → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hb : Bornology.IsBounded (Set.range φ)) (hu : UniformContinuous φ)
    {c : ℝ} (hc : ∀ y, H y (p + gradient φ y) ≤ c) :
    almostPeriodicEffectiveHamiltonian hH p ≤ c :=
  (hH.isGLB_almostPeriodicEffectiveHamiltonian p).1
    ⟨φ, hb, hu, isStaticViscositySubsolution_of_contDiffOn isOpen_univ hφ.contDiffOn
      fun y _ => sub_nonpos.2 (hc y)⟩

/-! ### Mollification of a bounded Lipschitz almost everywhere subsolution -/

/-- **The mollification step of Theorem 5.18** (Tran, `chapter-almostperiodic.tex`, proof lines
669–717): if a bounded Lipschitz `v` satisfies `H(y, p + Dv(y)) ≤ c` almost everywhere and `H` is
convex in the momentum, then for each `ε > 0` there is a smooth, bounded, Lipschitz `w` with
`H(y, p + Dw(y)) ≤ c + ε` for all `y`. The function `w` is the mollification of `v`; the estimate is
Jensen's inequality, `convexOn_map_gradient_mollify_modulus_le`. -/
private lemma exists_smooth_subsolution_ap {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ univ (H y))
    (p : Eu n) {c : ℝ} {K : ℝ≥0} {v : Eu n → ℝ}
    (hv : LipschitzWith K v) (hvb : Bornology.IsBounded (Set.range v))
    (hae : ∀ᵐ y ∂volume, H y (p + gradient v y) ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Eu n → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ Bornology.IsBounded (Set.range w) ∧
      UniformContinuous w ∧ ∀ y, H y (p + gradient w y) ≤ c + ε := by
  obtain ⟨r, hr, hmod⟩ := exists_modulus_ap hH p K ε hε
  obtain ⟨B, hB⟩ := hH.exists_bound (‖p‖ + K)
  obtain ⟨M, hM⟩ := hvb.subset_closedBall (0 : ℝ)
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) (bumpKernel (volume : Measure (Eu n)) r hr) :=
    bumpKernel_contDiff (volume : Measure (Eu n)) r hr
  have hρ_nn := bumpKernel_nonneg (volume : Measure (Eu n)) r hr
  have hρ_supp := tsupport_bumpKernel (volume : Measure (Eu n)) r hr
  have hρ_int := integral_bumpKernel (volume : Measure (Eu n)) r hr
  have hρ_comp := hasCompactSupport_bumpKernel (volume : Measure (Eu n)) r hr
  generalize bumpKernel (volume : Measure (Eu n)) r hr = ρ at *
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by simp)
  have hLip := lipschitzWith_mollify hv hρ1.continuous hρ_nn hρ_supp hρ_int
  refine ⟨ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v,
    contDiff_mollify_lipschitz hv hρ_cd hρ_supp, ?_, hLip.uniformContinuous, fun x => ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨M + K * r, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 := abs_mollify_sub_le hr.le hv hρ1.continuous hρ_nn hρ_supp hρ_int x
    have h2 := hM ⟨x, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h2 ⊢
    have := abs_sub_abs_le_abs_sub ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x) (v x)
    linarith
  · obtain ⟨_, _, hgrad_loc, hgrad_ae, _⟩ := lipschitz_weak_gradient hv
    have hgrad_eq : gradient v =
        fun y => WithLp.toLp 2 (fun i : Fin n => fderiv ℝ v y (EuclideanSpace.single i 1)) := by
      ext y i
      have h1 : ⟪gradient v y, EuclideanSpace.single i (1 : ℝ)⟫ =
          fderiv ℝ v y (EuclideanSpace.single i 1) := by
        rw [gradient]; exact InnerProductSpace.toDual_symm_apply
      dsimp only
      rw [← h1, PiLp.inner_apply]
      simp
    have hgrad_asm : AEStronglyMeasurable (gradient v) volume := by
      rw [hgrad_eq]; exact hgrad_loc.aestronglyMeasurable
    have hgrad_norm : ∀ᵐ y ∂volume, ‖gradient v y‖ ≤ (K : ℝ) := by
      rw [hgrad_eq]; exact hgrad_ae
    have hmp : MeasurePreserving (fun y : Eu n => x - y) volume volume :=
      Measure.measurePreserving_sub_left volume x
    have hgrad_sub_asm : AEStronglyMeasurable (fun y => gradient v (x - y)) volume :=
      hgrad_asm.comp_measurePreserving hmp
    have hgrad_sub_norm : ∀ᵐ y ∂volume, ‖gradient v (x - y)‖ ≤ (K : ℝ) :=
      hmp.quasiMeasurePreserving.ae hgrad_norm
    have hae_sub : ∀ᵐ y ∂volume, H (x - y) (p + gradient v (x - y)) ≤ c :=
      hmp.quasiMeasurePreserving.ae hae
    have hint_H : Integrable (fun y => ρ y * H (x - y) (p + gradient v (x - y))) volume := by
      have hdom : Integrable (fun y => ρ y * B) volume :=
        (hρ1.continuous.integrable_of_hasCompactSupport hρ_comp).mul_const B
      have hpair_asm : AEStronglyMeasurable (fun y => (x - y, p + gradient v (x - y))) volume :=
        (continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
          (aestronglyMeasurable_const.add hgrad_sub_asm)
      refine hdom.mono' (hρ1.continuous.aestronglyMeasurable.mul
        ((continuous_uncurry_ap hH).comp_aestronglyMeasurable hpair_asm)) ?_
      filter_upwards [hgrad_sub_norm] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y)]
      refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
      exact hB _ _ (by have := norm_add_le p (gradient v (x - y)); linarith)
    have hjensen : H x (p + gradient (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x) - ε ≤
        ∫ y, ρ y * H (x - y) (p + gradient v (x - y)) :=
      convexOn_map_gradient_mollify_modulus_le (H := fun x q => H x (p + q)) (ω := ε) hv hρ1
        hρ_nn hρ_supp hρ_int x (by simpa using convexOn_shift (hconv x) p 0) hint_H
        (fun y q hy hq => hmod x y q hy hq)
    have hle : ∫ y, ρ y * H (x - y) (p + gradient v (x - y)) ≤ c := by
      have hc_int : Integrable (fun y => ρ y * c) volume :=
        (hρ1.continuous.integrable_of_hasCompactSupport hρ_comp).mul_const c
      calc ∫ y, ρ y * H (x - y) (p + gradient v (x - y)) ≤ ∫ y, ρ y * c := by
            refine integral_mono_ae hint_H hc_int ?_
            filter_upwards [hae_sub] with y hy
            exact mul_le_mul_of_nonneg_left hy (hρ_nn y)
        _ = c := by rw [integral_mul_const, hρ_int, one_mul]
    linarith

/-- An almost optimal Lipschitz subsolution at level below `H̄(p) + ε` satisfies the equation
almost everywhere (Theorem 5.13 and Theorem 2.32). -/
private lemma exists_lipschitz_ae_ap {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ univ (H y))
    (p : Eu n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (v : Eu n → ℝ) (K : ℝ≥0), c < almostPeriodicEffectiveHamiltonian hH p + ε ∧
      LipschitzWith K v ∧ Bornology.IsBounded (Set.range v) ∧
      ∀ᵐ y ∂volume, H y (p + gradient v y) ≤ c := by
  obtain ⟨c, ⟨v, K, hvb, hvL, hvs⟩, hc⟩ :=
    (hH.isGLB_almostPeriodicEffectiveHamiltonian_lipschitz p).exists_between
      (show almostPeriodicEffectiveHamiltonian hH p <
        almostPeriodicEffectiveHamiltonian hH p + ε by linarith)
  refine ⟨c, v, K, hc.2, hvL, hvb, ?_⟩
  have := (isSubsolution_iff_ae_ap hH hconv p c hvL).1 hvs
  filter_upwards [this] with y hy
  linarith

/-! ### Theorem 5.18: the inf-sup formula -/

/-- **Theorem 5.18, the inf-sup formula** (Tran, `thm: AP inf-sup formula`,
`chapter-almostperiodic.tex`, statement lines 658–665, proof lines 669–717): under the standing
assumptions of Chapter 5, if `p ↦ H(y, p)` is convex for every `y`, then `H̄(p)` is the infimum,
over `φ ∈ C¹(ℝⁿ) ∩ BUC(ℝⁿ)`, of `sup_y H(y, p + Dφ(y))`.

The formula is stated with `IsGLB` on the set of levels `c` with `H(y, p + Dφ(y)) ≤ c` for every
`y`, so that neither the supremum nor the infimum can be a junk value. The infimum need not be
attained. `Dφ` is `gradient φ`, which is the true gradient since `φ` is `C¹`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_contDiff
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) :
    IsGLB {c : ℝ | ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ ∧
      Bornology.IsBounded (Set.range φ) ∧ UniformContinuous φ ∧
      ∀ y, H y (p + gradient φ y) ≤ c} (almostPeriodicEffectiveHamiltonian hH p) := by
  refine ⟨?_, ?_⟩
  · rintro c ⟨φ, hφ, hb, hu, hc⟩
    exact almostPeriodicEffectiveHamiltonian_le_of_contDiff hH p hφ hb hu hc
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨c, v, K, hc, hvL, hvb, hae⟩ := exists_lipschitz_ae_ap hH hconv p (half_pos hε)
    obtain ⟨φ, hφ, hφb, hφu, hφc⟩ :=
      exists_smooth_subsolution_ap hH hconv p hvL hvb hae (half_pos hε)
    have := hb ⟨φ, hφ.of_le (by simp), hφb, hφu, hφc⟩
    linarith

/-! ### Corollary 5.19: the almost everywhere formula -/

/-- **Corollary 5.19** (Tran, `coro: formula AP H bar a.e.`, `chapter-almostperiodic.tex`,
lines 720–728): under the standing assumptions of Chapter 5, if `p ↦ H(y, p)` is convex for every
`y`, then `H̄(p)` is the infimum of the levels `c` for which some bounded Lipschitz `v` satisfies
`H(y, p + Dv(y)) ≤ c` for almost every `y ∈ ℝⁿ`.

Stated with `IsGLB`. A Lipschitz function is uniformly continuous, so "`Lip ∩ BUC`" is "bounded
and Lipschitz". `Dv` is `gradient v`, which is the true gradient almost everywhere by Rademacher's
theorem; where `v` is not differentiable Mathlib's `gradient` is `0`, a null set that the
"almost every" ignores. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_ae
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) :
    IsGLB {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, (∃ K : ℝ≥0, LipschitzWith K v) ∧
      Bornology.IsBounded (Set.range v) ∧
      ∀ᵐ y ∂MeasureTheory.volume, H y (p + gradient v y) ≤ c}
      (almostPeriodicEffectiveHamiltonian hH p) := by
  refine ⟨?_, ?_⟩
  · rintro c ⟨v, ⟨K, hL⟩, hb, hae⟩
    refine (hH.isGLB_almostPeriodicEffectiveHamiltonian p).1
      ⟨v, hb, hL.uniformContinuous, ?_⟩
    exact (isSubsolution_iff_ae_ap hH hconv p c hL).2
      (by filter_upwards [hae] with y hy; linarith)
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨c, v, K, hc, hvL, hvb, hae⟩ := exists_lipschitz_ae_ap hH hconv p hε
    have := hb ⟨v, ⟨K, hvL⟩, hvb, hae⟩
    linarith

/-! ### Theorem 5.20: convexity -/

private lemma isBounded_range_comb {n : ℕ} {φ ψ : Eu n → ℝ}
    (hφ : Bornology.IsBounded (Set.range φ)) (hψ : Bornology.IsBounded (Set.range ψ))
    (a b : ℝ) : Bornology.IsBounded (Set.range fun y => a * φ y + b * ψ y) := by
  obtain ⟨M, hM⟩ := hφ.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := hψ.subset_closedBall (0 : ℝ)
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨|a| * M + |b| * N, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 := hM ⟨x, rfl⟩
  have h2 := hN ⟨x, rfl⟩
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1 h2 ⊢
  calc |a * φ x + b * ψ x| ≤ |a * φ x| + |b * ψ x| := abs_add_le _ _
    _ = |a| * |φ x| + |b| * |ψ x| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * M + |b| * N :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

private lemma uniformContinuous_comb {n : ℕ} {φ ψ : Eu n → ℝ} (hφ : UniformContinuous φ)
    (hψ : UniformContinuous ψ) (a b : ℝ) : UniformContinuous fun y => a * φ y + b * ψ y := by
  have h1 : UniformContinuous fun y => a * φ y := (uniformContinuous_const_smul a).comp hφ
  have h2 : UniformContinuous fun y => b * ψ y := (uniformContinuous_const_smul b).comp hψ
  exact h1.add h2

/-- **Theorem 5.20, convexity of `H̄`** (Tran, `thm: AP H bar convex`,
`chapter-almostperiodic.tex`, lines 733–737): under the standing assumptions of Chapter 5, if
`p ↦ H(y, p)` is convex for every `y`, then the almost periodic effective Hamiltonian is convex
on `ℝⁿ`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.convexOn_almostPeriodicEffectiveHamiltonian
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y)) :
    ConvexOn ℝ Set.univ (almostPeriodicEffectiveHamiltonian hH) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c₁, ⟨φ, hφ1, hφb, hφu, hφc⟩, hc₁⟩ :=
    (hH.isGLB_almostPeriodicEffectiveHamiltonian_contDiff hconv p).exists_between
      (show almostPeriodicEffectiveHamiltonian hH p <
        almostPeriodicEffectiveHamiltonian hH p + ε by linarith)
  obtain ⟨c₂, ⟨ψ, hψ1, hψb, hψu, hψc⟩, hc₂⟩ :=
    (hH.isGLB_almostPeriodicEffectiveHamiltonian_contDiff hconv q).exists_between
      (show almostPeriodicEffectiveHamiltonian hH q <
        almostPeriodicEffectiveHamiltonian hH q + ε by linarith)
  have hle := almostPeriodicEffectiveHamiltonian_le_of_contDiff hH (a • p + b • q)
    (φ := fun y => a * φ y + b * ψ y)
    ((contDiff_const.mul hφ1).add (contDiff_const.mul hψ1))
    (isBounded_range_comb hφb hψb a b) (uniformContinuous_comb hφu hψu a b)
    (c := a * c₁ + b * c₂)
    (fun y => by
      rw [gradient_comb (hφ1.differentiable one_ne_zero) (hψ1.differentiable one_ne_zero)
        a b y]
      have e : a • p + b • q + (a • gradient φ y + b • gradient ψ y) =
          a • (p + gradient φ y) + b • (q + gradient ψ y) := by
        simp only [smul_add]; abel
      rw [e]
      have := (hconv y).2 (mem_univ (p + gradient φ y)) (mem_univ (q + gradient ψ y)) ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith [hφc y, hψc y])
  simp only [smul_eq_mul]
  nlinarith [hc₁.2, hc₂.2]

/-! ### Corollary 5.21: evenness -/

/-- **Corollary 5.21, evenness of `H̄`** (Tran, `coro: AP H bar even`,
`chapter-almostperiodic.tex`, lines 741–745): under the standing assumptions of Chapter 5, if
`p ↦ H(y, p)` is convex and even for every `y`, then `H̄(-p) = H̄(p)` for every `p`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_neg
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (heven : ∀ y p, H y (-p) = H y p) (p : EuclideanSpace ℝ (Fin n)) :
    almostPeriodicEffectiveHamiltonian hH (-p) = almostPeriodicEffectiveHamiltonian hH p := by
  have key : ∀ p : Eu n,
      almostPeriodicEffectiveHamiltonian hH (-p) ≤ almostPeriodicEffectiveHamiltonian hH p := by
    intro p
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨c, ⟨φ, hφ, hφb, hφu, hφc⟩, hc⟩ :=
      (hH.isGLB_almostPeriodicEffectiveHamiltonian_contDiff hconv p).exists_between
        (show almostPeriodicEffectiveHamiltonian hH p <
          almostPeriodicEffectiveHamiltonian hH p + ε by linarith)
    have := almostPeriodicEffectiveHamiltonian_le_of_contDiff hH (-p) (φ := fun y => -φ y)
      hφ.neg
      (by
        have := hφb
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at this ⊢
        obtain ⟨M, hM⟩ := this
        refine ⟨M, ?_⟩
        rintro _ ⟨x, rfl⟩
        have h1 := hM ⟨x, rfl⟩
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1 ⊢
        rwa [abs_neg])
      (uniformContinuous_neg.comp hφu) (c := c) fun y => by
        have hg : gradient (fun y => -φ y) y = -gradient φ y := by
          have hfd : fderiv ℝ (fun y => -φ y) y = -fderiv ℝ φ y :=
            ((hφ.differentiable one_ne_zero y).hasFDerivAt.neg).fderiv
          simp only [gradient, hfd, map_neg]
        rw [hg, show -p + -gradient φ y = -(p + gradient φ y) by abel, heven]
        exact hφc y
    linarith [hc.2]
  exact le_antisymm (key p) (by simpa using key (-p))

end PDEBase.HamiltonJacobi

end
