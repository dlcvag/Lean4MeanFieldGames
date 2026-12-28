/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HopfLaxViscosity
import PDEBase.HamiltonJacobi.HamiltonianBounds
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.HamiltonJacobi.TonelliHamiltonianBasics
import PDEBase.HamiltonJacobi.EffectiveHamiltonian
import PDEBase.Spec.HamiltonJacobi.HomogenizationRate

/-!
# The Hopf–Lax formula for the effective problem

For the effective Hamiltonian `H̄` (convex, continuous and superlinear), a solution `u` of
`u_t + H̄(Du) = 0` that is bounded and Lipschitz on every strip, with bounded Lipschitz initial
datum `u₀`, is given by the Hopf–Lax formula (Tran, Theorem 2.26 with the uniqueness of
Theorem 1.38). The uniqueness proved in the library asks for a solution that is Lipschitz on the
whole half-line `t ≥ 0`; here the solution is Lipschitz on each strip only, so the comparison is
applied on `[0, T]` to the truncation `u (min t T, ·)`.

## Main declarations

* `PDEBase.HamiltonJacobi.effectiveHamiltonian_superlinear_bound`: `H̄` has superlinear growth,
  from the uniform superlinearity of a Tonelli Hamiltonian.
* `PDEBase.HamiltonJacobi.eq_of_isBoundedLipschitzOnStrips`: two solutions that are bounded and
  Lipschitz on strips, with the same initial values, coincide.
* `PDEBase.HamiltonJacobi.hopfLax_formula_of_strips`: the Hopf–Lax formula, with attained
  minimum, for such a solution.
* `PDEBase.HamiltonJacobi.lipschitzWith_of_strips`: `u (t, ·)` is `K`-Lipschitz for `t > 0`.
-/

set_option autoImplicit false

open Set Filter Topology Metric

open scoped NNReal RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Superlinearity of the effective Hamiltonian -/

/-- The effective Hamiltonian of a periodic Tonelli Hamiltonian grows faster than every linear
function: `K ‖p‖ ≤ H̄(p)` for `‖p‖` large. It follows from `min_y H(y, p) ≤ H̄(p)` and the
superlinearity of `H`, uniform in `y`. -/
theorem effectiveHamiltonian_superlinear_bound {n : ℕ} {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ) (K : ℝ) :
    ∃ R : ℝ, ∀ p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → K * ‖p‖ ≤ effectiveHamiltonian hH p := by
  obtain ⟨R, hR⟩ := IsTonelliHamiltonian.superlinear hH hT K
  exact ⟨R, fun p hp =>
    (le_ciInf fun y => hR y p hp).trans (hH.effectiveHamiltonian_rough_bounds p).1⟩

/-! ### A Hamiltonian of the Riesz-dual form -/

private lemma hamiltonian_bdd_uc {n : ℕ} {Hb : E n → ℝ} (hcont : Continuous Hb) (Λ : ℝ) :
    (∃ M : ℝ, ∀ (_ : E n) (p : E n →L[ℝ] ℝ), ‖p‖ ≤ Λ →
      |Hb ((InnerProductSpace.toDual ℝ (E n)).symm p)| ≤ M) ∧
    UniformContinuousOn (Function.uncurry fun (_ : E n) (D : E n →L[ℝ] ℝ) =>
        Hb ((InnerProductSpace.toDual ℝ (E n)).symm D))
      (univ ×ˢ closedBall (0 : E n →L[ℝ] ℝ) Λ) := by
  have hnorm : ∀ D : E n →L[ℝ] ℝ, ‖(InnerProductSpace.toDual ℝ (E n)).symm D‖ = ‖D‖ :=
    fun D => LinearIsometryEquiv.norm_map _ D
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : E n) Λ).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨m, fun x D hD => ?_⟩
    have hmem : (InnerProductSpace.toDual ℝ (E n)).symm D ∈ closedBall (0 : E n) Λ := by
      rw [mem_closedBall_zero_iff, hnorm]; exact hD
    simpa [Real.norm_eq_abs] using hm _ hmem
  · have hUC : UniformContinuousOn Hb (closedBall (0 : E n) Λ) :=
      (isCompact_closedBall (0 : E n) Λ).uniformContinuousOn_of_continuous hcont.continuousOn
    have hf : UniformContinuous fun c : E n × (E n →L[ℝ] ℝ) =>
        (InnerProductSpace.toDual ℝ (E n)).symm c.2 :=
      (InnerProductSpace.toDual ℝ (E n)).symm.isometry.uniformContinuous.comp uniformContinuous_snd
    have hmaps : MapsTo (fun c : E n × (E n →L[ℝ] ℝ) =>
        (InnerProductSpace.toDual ℝ (E n)).symm c.2)
        (univ ×ˢ closedBall (0 : E n →L[ℝ] ℝ) Λ) (closedBall (0 : E n) Λ) := by
      intro c hc
      rw [mem_closedBall_zero_iff, hnorm]
      exact mem_closedBall_zero_iff.mp hc.2
    exact hUC.comp hf.uniformContinuousOn hmaps

/-! ### Bounded and Lipschitz on strips -/

/-- The truncation `(t, x) ↦ w (min t T, x)` of a function of space and time. -/
private def truncT {n : ℕ} (T : ℝ) (w : ℝ × E n → ℝ) : ℝ × E n → ℝ :=
  fun p => w (min p.1 T, p.2)

private lemma truncT_eq_of_le {n : ℕ} {T : ℝ} {w : ℝ × E n → ℝ} {p : ℝ × E n} (h : p.1 ≤ T) :
    truncT T w p = w p := by
  simp [truncT, min_eq_left h]

private lemma strip_mem {n : ℕ} {T t : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T) (x : E n) :
    (min t T, x) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (E n)) :=
  ⟨⟨le_min ht hT, min_le_right _ _⟩, trivial⟩

private lemma trunc_data {n : ℕ} {w : ℝ × E n → ℝ} (hw : IsBoundedLipschitzOnStrips w) {T : ℝ}
    (hT : 0 < T) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      Bornology.IsBounded (truncT T w '' (Icc (0 : ℝ) T ×ˢ (univ : Set (E n)))) ∧
      UniformContinuousOn (truncT T w) (Icc (0 : ℝ) T ×ˢ (univ : Set (E n))) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x y : E n,
        |truncT T w (t, x) - truncT T w (t, y)| ≤ Λ * ‖x - y‖ := by
  obtain ⟨M, L, h⟩ := hw T
  refine ⟨|L|, abs_nonneg L, ?_, ?_, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, truncT_eq_of_le hq.1.2]
    exact (h q hq).1
  · rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε / (|L| + 1), div_pos hε (by positivity), fun a ha b hb hab => ?_⟩
    rw [Real.dist_eq, truncT_eq_of_le ha.1.2, truncT_eq_of_le hb.1.2]
    have h1 := (h a ha).2 b hb
    have h2 : L * dist a b ≤ |L| * dist a b :=
      mul_le_mul_of_nonneg_right (le_abs_self L) dist_nonneg
    have h3 : |L| * dist a b ≤ |L| * (ε / (|L| + 1)) :=
      mul_le_mul_of_nonneg_left hab.le (abs_nonneg L)
    have h4 : |L| * (ε / (|L| + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg L]
    linarith
  · intro t ht x y
    have hq := strip_mem (x := x) ht hT.le
    have hq' := strip_mem (x := y) ht hT.le
    have h1 := (h _ hq).2 _ hq'
    have hd : dist ((min t T, x) : ℝ × E n) (min t T, y) = ‖x - y‖ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_eq_right (norm_nonneg _)
    rw [hd] at h1
    have h2 : L * ‖x - y‖ ≤ |L| * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)
    simp only [truncT]
    linarith

/-- Locality of the viscosity property on an open time interval: a function that agrees with a
solution for `t < T` is a solution on `(0, T)`. -/
private lemma isViscositySolution_congr_of_lt {n : ℕ} {T : ℝ}
    {H : ℝ → E n → (E n →L[ℝ] ℝ) → ℝ} {u v : ℝ × E n → ℝ}
    (huv : ∀ p : ℝ × E n, p.1 < T → u p = v p)
    (hu : IsViscositySolution (Ioo 0 T) H u) : IsViscositySolution (Ioo 0 T) H v := by
  have key : ∀ (φ : ℝ × E n → ℝ) (t₀ : ℝ), t₀ < T → ∀ x₀ : E n,
      (fun p => v p - φ p) =ᶠ[𝓝 (t₀, x₀)] fun p => u p - φ p := by
    intro φ t₀ ht₀ x₀
    have hev : ∀ᶠ p : ℝ × E n in 𝓝 (t₀, x₀), p.1 < T :=
      (continuous_fst.tendsto (t₀, x₀)).eventually (gt_mem_nhds ht₀)
    filter_upwards [hev] with p hp
    rw [huv p hp]
  constructor
  · rw [isViscositySubsolution_iff_isLocalMax isOpen_Ioo]
    intro φ hφ t₀ ht₀ x₀ hmax
    refine (isViscositySubsolution_iff_isLocalMax isOpen_Ioo).1 hu.1 φ hφ t₀ ht₀ x₀ ?_
    exact hmax.congr (key φ t₀ ht₀.2 x₀)
  · rw [isViscositySupersolution_iff_isLocalMin isOpen_Ioo]
    intro φ hφ t₀ ht₀ x₀ hmin
    refine (isViscositySupersolution_iff_isLocalMin isOpen_Ioo).1 hu.2 φ hφ t₀ ht₀ x₀ ?_
    exact hmin.congr (key φ t₀ ht₀.2 x₀)

/-- **Uniqueness among solutions that are bounded and Lipschitz on strips.** For a continuous
Hamiltonian `H̄`, two solutions of `u_t + H̄(Du) = 0` on `(0, ∞) × ℝⁿ`, each bounded and Lipschitz
on every strip `[0, T] × ℝⁿ`, with the same initial values, are equal for `t ≥ 0`. It is
`cauchy_comparison_of_lipschitz_solutions` on `[0, T]`, applied to the truncations at `T`. -/
theorem eq_of_isBoundedLipschitzOnStrips {n : ℕ} {Hb : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : Continuous Hb)
    {u v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => Hb ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u)
    (hv : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => Hb ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) v)
    (hus : IsBoundedLipschitzOnStrips u) (hvs : IsBoundedLipschitzOnStrips v)
    (hinit : ∀ x, u (0, x) = v (0, x)) :
    ∀ t : ℝ, 0 ≤ t → ∀ x, u (t, x) = v (t, x) := by
  intro t ht x
  have hT : 0 < t + 1 := by linarith
  obtain ⟨Λu, hΛu, hub, huu, hux⟩ := trunc_data hus hT
  obtain ⟨Λv, hΛv, hvb, hvu, hvx⟩ := trunc_data hvs hT
  let Λ : ℝ := max Λu Λv
  have hΛ : 0 ≤ Λ := hΛu.trans (le_max_left _ _)
  obtain ⟨⟨M, hM⟩, huc⟩ := hamiltonian_bdd_uc hcont Λ
  have hu' : IsViscositySolution (Ioo 0 (t + 1))
      (fun _ _ ℓ => Hb ((InnerProductSpace.toDual ℝ (E n)).symm ℓ)) (truncT (t + 1) u) :=
    isViscositySolution_congr_of_lt (fun p hp => (truncT_eq_of_le hp.le).symm)
      (isViscositySolution_mono isOpen_Ioo (fun _ hr => hr.1) hu)
  have hv' : IsViscositySolution (Ioo 0 (t + 1))
      (fun _ _ ℓ => Hb ((InnerProductSpace.toDual ℝ (E n)).symm ℓ)) (truncT (t + 1) v) :=
    isViscositySolution_congr_of_lt (fun p hp => (truncT_eq_of_le hp.le).symm)
      (isViscositySolution_mono isOpen_Ioo (fun _ hr => hr.1) hv)
  have hux' : ∀ s : ℝ, 0 ≤ s → ∀ a b : E n,
      |truncT (t + 1) u (s, a) - truncT (t + 1) u (s, b)| ≤ Λ * ‖a - b‖ := fun s hs a b =>
    (hux s hs a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hvx' : ∀ s : ℝ, 0 ≤ s → ∀ a b : E n,
      |truncT (t + 1) v (s, a) - truncT (t + 1) v (s, b)| ≤ Λ * ‖a - b‖ := fun s hs a b =>
    (hvx s hs a b).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hpt : (t, x) ∈ Icc (0 : ℝ) (t + 1) ×ˢ (univ : Set (E n)) :=
    ⟨⟨ht, by linarith⟩, trivial⟩
  have e0 : ∀ w : ℝ × E n → ℝ, ∀ y : E n, truncT (t + 1) w (0, y) = w (0, y) := fun w y =>
    truncT_eq_of_le (by change (0 : ℝ) ≤ t + 1; linarith)
  have hinit' : ∀ y : E n, truncT (t + 1) u (0, y) ≤ truncT (t + 1) v (0, y) := fun y => by
    rw [e0, e0, hinit y]
  have hinit'' : ∀ y : E n, truncT (t + 1) v (0, y) ≤ truncT (t + 1) u (0, y) := fun y => by
    rw [e0, e0, hinit y]
  have h1 := cauchy_comparison_of_lipschitz_solutions hT hΛ hM huc hub huu hvb hvu hux' hvx'
    hu'.1 hv'.2 hinit' _ hpt
  have h2 := cauchy_comparison_of_lipschitz_solutions hT hΛ hM huc hvb hvu hub huu hvx' hux'
    hv'.1 hu'.2 hinit'' _ hpt
  have e : ∀ w : ℝ × E n → ℝ, truncT (t + 1) w (t, x) = w (t, x) := fun w =>
    truncT_eq_of_le (by change t ≤ t + 1; linarith)
  rw [e, e] at h1 h2
  exact le_antisymm h1 h2

/-! ### The Hopf–Lax function is bounded and Lipschitz on strips -/

private lemma isBoundedLipschitzOnStrips_of_global {n : ℕ} {w : ℝ × E n → ℝ} {A B Mg : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : E n,
      |w (t, x) - w (s, y)| ≤ A * ‖x - y‖ + B * |t - s|)
    (hbd : ∀ x : E n, |w (0, x)| ≤ Mg) : IsBoundedLipschitzOnStrips w := by
  intro T
  refine ⟨Mg + B * |T|, A + B, ?_⟩
  rintro ⟨t, x⟩ ⟨⟨ht0, htT⟩, -⟩
  refine ⟨?_, ?_⟩
  · have h := hlip t ht0 0 le_rfl x x
    rw [sub_self, norm_zero, mul_zero, zero_add, sub_zero, abs_of_nonneg ht0] at h
    have h1 : |w (t, x)| ≤ |w (0, x)| + |w (t, x) - w (0, x)| := by
      have := abs_add_le (w (0, x)) (w (t, x) - w (0, x))
      simpa using this
    have h2 : B * t ≤ B * |T| := mul_le_mul_of_nonneg_left (htT.trans (le_abs_self T)) hB
    linarith [hbd x]
  · rintro ⟨s, y⟩ ⟨⟨hs0, -⟩, -⟩
    have h := hlip t ht0 s hs0 x y
    have hd1 : ‖x - y‖ ≤ dist ((t, x) : ℝ × E n) (s, y) := by
      rw [Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
    have hd2 : |t - s| ≤ dist ((t, x) : ℝ × E n) (s, y) := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have := mul_le_mul_of_nonneg_left hd1 hA
    have := mul_le_mul_of_nonneg_left hd2 hB
    nlinarith

/-! ### The Hopf–Lax formula -/

/-- **The Hopf–Lax formula for the effective problem** (Tran, Theorem 2.26, with uniqueness as in
Theorem 1.38). Let `H̄` be convex, continuous and superlinear, `u₀` bounded and `K`-Lipschitz, and
`u` a solution of `u_t + H̄(Du) = 0` on `(0, ∞) × ℝⁿ`, bounded and Lipschitz on every strip, with
`u(0, ·) = u₀`. Then for `t > 0` the value `u (t, x)` is the least element of
`{ t L̄((x - y)/t) + u₀(y) | y }`, where `L̄` is the Legendre transform of `H̄`. -/
theorem hopfLax_formula_of_strips {n : ℕ} {Hb : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ Hb) (hcont : Continuous Hb)
    (hsup : ∀ K : ℝ, ∃ R : ℝ, ∀ p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → K * ‖p‖ ≤ Hb p)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀))
    {K : ℝ≥0} (hu₀L : LipschitzWith K u₀)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => Hb ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (hu_strip : IsBoundedLipschitzOnStrips u) :
    ∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin n),
      IsLeast (Set.range fun y => t * lagrangianOfHamiltonian (fun _ => Hb) 0 (t⁻¹ • (x - y)) +
        u₀ y) (u (t, x)) := by
  have hs : Superlinear Hb :=
    superlinear_of_uniform (H := fun _ => Hb) (fun K' => (hsup K').imp fun R h _ p hp => h p hp) 0
  have hL_conv : ConvexOn ℝ Set.univ (lagrangianOfHamiltonian (fun _ => Hb) 0) :=
    convexOn_lagrangianOfHamiltonian (H := fun _ => Hb) (x := 0) hconv hs
  have hL_sup : Superlinear (lagrangianOfHamiltonian (fun _ => Hb) 0) :=
    superlinear_lagrangianOfHamiltonian (H := fun _ => Hb) (x := 0) hconv hs
  set L : EuclideanSpace ℝ (Fin n) → ℝ := lagrangianOfHamiltonian (fun _ => Hb) 0 with hLdef
  obtain ⟨hv_sol, -⟩ := hopfLax_isViscositySolution hconv hs hu₀L
  have hG : ∀ K' : ℝ, ∃ M, ∀ q, K' * ‖q‖ - M ≤ L q := fun K' =>
    hL_sup.exists_bound hL_conv K'
  obtain ⟨M, hM⟩ := hG (K : ℝ)
  let C : ℝ := max M (L 0)
  have hC0 : L 0 ≤ C := le_max_right _ _
  have hC : ∀ z, (K : ℝ) * ‖z‖ - L z ≤ C := fun z => by
    have := hM z
    have : M ≤ C := le_max_left _ _
    linarith
  have hC_nonneg : 0 ≤ C := by
    have := hC 0
    simp only [norm_zero, mul_zero, zero_sub] at this
    linarith
  obtain ⟨Mg, hMg⟩ := hu₀b.exists_norm_le
  have hv_lip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin n),
      |hopfLax L u₀ x t - hopfLax L u₀ y s| ≤ K * ‖x - y‖ + C * |t - s| :=
    fun t ht s hs x y => hopfLax_lipschitz hL_conv hG hu₀L hC0 hC hs ht x y
  have hv_strip : IsBoundedLipschitzOnStrips (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      hopfLax L u₀ p.2 p.1) :=
    isBoundedLipschitzOnStrips_of_global (Mg := Mg) K.coe_nonneg hC_nonneg
      (fun t ht s hs x y => hv_lip t ht s hs x y)
      (fun x => by
        rw [hopfLax_zero]
        simpa using hMg _ ⟨x, rfl⟩)
  have heq := eq_of_isBoundedLipschitzOnStrips hcont hu hv_sol hu_strip hv_strip
    (fun x => by simpa [hopfLax_zero] using hu_init x)
  intro t ht x
  rw [heq t ht.le x]
  exact hopfLax_isLeast hL_conv hL_sup hu₀L x ht

/-- For `t > 0`, `x ↦ u (t, x)` is `K`-Lipschitz, where `K` is the Lipschitz constant of the
initial datum: the Hopf–Lax function is `K`-Lipschitz in space (Evans, §3.3.2, Lemma 2). -/
theorem lipschitzWith_of_strips {n : ℕ} {Hb : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ Hb) (hcont : Continuous Hb)
    (hsup : ∀ K : ℝ, ∃ R : ℝ, ∀ p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → K * ‖p‖ ≤ Hb p)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀))
    {K : ℝ≥0} (hu₀L : LipschitzWith K u₀)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => Hb ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (hu_strip : IsBoundedLipschitzOnStrips u)
    {t : ℝ} (ht : 0 < t) : LipschitzWith K (fun x => u (t, x)) := by
  have hs : Superlinear Hb :=
    superlinear_of_uniform (H := fun _ => Hb) (fun K' => (hsup K').imp fun R h _ p hp => h p hp) 0
  have hL_conv : ConvexOn ℝ Set.univ (lagrangianOfHamiltonian (fun _ => Hb) 0) :=
    convexOn_lagrangianOfHamiltonian (H := fun _ => Hb) (x := 0) hconv hs
  have hL_sup : Superlinear (lagrangianOfHamiltonian (fun _ => Hb) 0) :=
    superlinear_lagrangianOfHamiltonian (H := fun _ => Hb) (x := 0) hconv hs
  have hG := fun K' : ℝ => hL_sup.exists_bound hL_conv K'
  have hlip := hopfLax_lipschitz_space hG hu₀L ht.le
  have hform := hopfLax_formula_of_strips hconv hcont hsup hu₀b hu₀L hu hu_init hu_strip t ht
  have hval : ∀ x, u (t, x) = hopfLax (lagrangianOfHamiltonian (fun _ => Hb) 0) u₀ x t := by
    intro x
    rw [hopfLax_of_pos ht]
    have h1 := (hform x).unique (hopfLax_isLeast hL_conv hL_sup hu₀L x ht)
    rw [hopfLax_of_pos ht] at h1
    exact h1
  have : (fun x => u (t, x)) = fun x => hopfLax (lagrangianOfHamiltonian (fun _ => Hb) 0) u₀ x t :=
    funext hval
  rw [this]
  exact hlip

end PDEBase.HamiltonJacobi
