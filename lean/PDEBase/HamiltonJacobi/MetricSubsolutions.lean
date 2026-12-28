/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StaticViscosity
import PDEBase.HamiltonJacobi.StaticSupremum
import PDEBase.HamiltonJacobi.StaticLipschitz
import PDEBase.HamiltonJacobi.ConvexSubsolutions
import AnalysisBase.Convex.SupergradientLipschitz
import PDEBase.Spec.HamiltonJacobi.MetricSubsolutions
import PDEBase.HamiltonJacobi.PerronStatic
import PDEBase.HamiltonJacobi.StaticViscosityTest
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# Maximal Subsolutions with a Vertex and the Metric Function `m_μ`

This file formalizes the non-Perron parts of Section 2.6 (`chapter2-HJ.tex`, lines 1461–1681) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*:

1. Admissible subsolution levels `{μ | ∃ v ∈ Lip(ℝⁿ), H(x, Dv) ≤ μ}` are nonempty, closed
   upwards, and bounded below under `IsCoerciveStaticHamiltonian H` (lines 1480–1484).
2. Uniform Lipschitz constant `C_μ` for every global subsolution at level `μ`
   (Theorem 2.39 proof, lines 1504–1512).
3. Remark 2.40 (lines 1524–1533): for `n > 0` and convex `H`, a Lipschitz subsolution on
   `ℝⁿ \ {y}` is a global subsolution on `ℝⁿ`.
4. Definition 2.44 and Corollary 2.41 (lines 1485–1491, 1536–1543, 1621–1627): `m_μ(x, y)` and
   `m_μ(x) = m_μ(x, 0)`, finiteness of the supremum, and equality with the punctured-space
   supremum.
5. Properties of `x ↦ m_μ(x, y)`: vanishing at `y`, `C_μ`-Lipschitz, `m_μ(x, y) ≤ C_μ dist x y`,
   and global static viscosity subsolution on `ℝⁿ`.
6. Theorem 2.45(ii) (lines 1648–1681): triangle inequality `m_μ(x, z) ≤ m_μ(x, y) + m_μ(y, z)`.

The five definitions are in `PDEBase.Spec.HamiltonJacobi.MetricSubsolutions`.

## Main declarations

* `globalLipschitzSubsolutions`, `admissibleSubsolutionLevels`, `criticalSubsolutionLevel`,
  `metricSubsolution`, `maximalSubsolution`
* `admissibleSubsolutionLevels_upperClosed`, `admissibleSubsolutionLevels_nonempty`,
  `admissibleSubsolutionLevels_bddBelow`
* `lipschitzWith_of_isStaticViscositySubsolution_sub`
* `isStaticViscositySubsolution_of_punctured`
* `metricSubsolution_bddAbove`, `metricSubsolution_eq_sSup_punctured`
* `metricSubsolution_self`, `metricSubsolution_lipschitzWith`, `metricSubsolution_le_mul_dist`,
  `metricSubsolution_isStaticViscositySubsolution`
* `metricSubsolution_triangle`
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Helper lemmas -/

private lemma frechetSuperdiffWithin_sub_const {n : ℕ} (Ω : Set (E n)) (v : E n → ℝ) (c : ℝ)
    (x : E n) :
    frechetSuperdiffWithin Ω (fun z => v z - c) x = frechetSuperdiffWithin Ω v x := by
  ext p
  simp only [frechetSuperdiffWithin, Set.mem_ofPred_eq]
  constructor <;> intro hp ε hε <;> filter_upwards [hp ε hε] with h hh <;> linarith

private lemma isStaticViscositySubsolution_sub_const {n : ℕ}
    {Ω : Set (E n)} {H : E n → E n → ℝ} {μ c : ℝ} {v : E n → ℝ}
    (hv : IsStaticViscositySubsolution Ω (fun x _ p => H x p - μ) v) :
    IsStaticViscositySubsolution Ω (fun x _ p => H x p - μ) (fun x => v x - c) := by
  intro x hx p hp
  rw [frechetSuperdiffWithin_sub_const] at hp
  exact hv x hx p hp

/-! ### Item 1: Admissible subsolution levels (lines 1480–1484) -/

/-- **Upward closure of admissible subsolution levels** (Tran, `chapter2-HJ.tex`,
lines 1480–1484): if `H(x, Dv) ≤ μ` admits a Lipschitz viscosity subsolution and `μ ≤ ν`, then
`H(x, Dv) ≤ ν` admits the same Lipschitz viscosity subsolution. -/
theorem admissibleSubsolutionLevels_upperClosed {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ ν : ℝ} (hμ : μ ∈ admissibleSubsolutionLevels H) (hle : μ ≤ ν) :
    ν ∈ admissibleSubsolutionLevels H := by
  obtain ⟨v, hv_lip, hv_sub⟩ := hμ
  refine ⟨v, hv_lip, fun x hx p hp => ?_⟩
  have h := hv_sub x hx p hp
  linarith

/-- **Nonemptiness of admissible subsolution levels** (Tran, `chapter2-HJ.tex`, lines 1480–1484):
under `IsCoerciveStaticHamiltonian H`, `v ≡ 0` is a Lipschitz subsolution at level
`μ = sup_x |H(x, 0)|`. -/
theorem admissibleSubsolutionLevels_nonempty {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) :
    (admissibleSubsolutionLevels H).Nonempty := by
  obtain ⟨M, hM⟩ := isCoerciveStaticHamiltonian_bdd hH 1 one_pos
  refine ⟨M, fun _ => 0, ⟨0, LipschitzWith.const 0⟩, ?_⟩
  refine isStaticViscositySubsolution_of_contDiffOn isOpen_univ contDiffOn_const fun x _ => ?_
  have hgrad : gradient (fun _ : E n => (0 : ℝ)) x = 0 := by simp [gradient]
  rw [hgrad]
  have h0 : |H x 0| ≤ M := hM x 0 (by simp)
  linarith [(abs_le.mp h0).2]

/-- **Lower bound on admissible subsolution levels** (Tran, `chapter2-HJ.tex`, lines 1480–1484):
under `IsCoerciveStaticHamiltonian H`, `H` is bounded below on `ℝⁿ × ℝⁿ`, so
`admissibleSubsolutionLevels H` is bounded below (and `μ_* = criticalSubsolutionLevel H` is a
genuine infimum). -/
theorem admissibleSubsolutionLevels_bddBelow {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) :
    BddBelow (admissibleSubsolutionLevels H) := by
  obtain ⟨C, hC⟩ := hH.exists_norm_le_of_le 0
  obtain ⟨M, hM⟩ := isCoerciveStaticHamiltonian_bdd hH ((C : ℝ) + 1) (by positivity)
  refine ⟨min 0 (-M), ?_⟩
  rintro μ ⟨v, ⟨K, hv_lip⟩, hv_sub⟩
  -- Pick a point x where v is differentiable (Rademacher's theorem)
  have hex : ∃ x : E n, DifferentiableAt ℝ v x := by
    by_contra hnone
    push Not at hnone
    have huniv : volume (Set.univ : Set (E n)) = 0 := by
      have hsub : (Set.univ : Set (E n)) ⊆ {x | ¬ DifferentiableAt ℝ v x} := fun x _ => hnone x
      exact measure_mono_null hsub (ae_iff.mp hv_lip.ae_differentiableAt)
    have hpos : 0 < volume (Set.univ : Set (E n)) :=
      isOpen_univ.measure_pos volume ⟨0, trivial⟩
    exact hpos.ne' huniv
  obtain ⟨x, hx⟩ := hex
  have hineq : H x (gradient v x) - μ ≤ 0 :=
    staticViscositySubsolution_le_zero_of_differentiableAt hv_sub trivial hx
  by_cases hle : H x (gradient v x) ≤ 0
  · have hnorm : ‖gradient v x‖ < (C : ℝ) + 1 :=
      lt_of_le_of_lt (hC x (gradient v x) hle) (by linarith)
    have habs := hM x (gradient v x) hnorm
    have hlb : -M ≤ H x (gradient v x) := (abs_le.mp habs).1
    exact (min_le_right 0 (-M)).trans (by linarith)
  · push Not at hle
    exact (min_le_left 0 (-M)).trans (by linarith)

/-! ### Item 2: Uniform Lipschitz constant `C_μ` (Theorem 2.39 proof, lines 1504–1512) -/

/-- **Uniform Lipschitz constant for subsolutions at level `μ`** (Tran, Theorem 2.39 proof,
`chapter2-HJ.tex`, lines 1504–1512): if `Cμ : ℝ≥0` bounds `‖p‖` on `H(x, p) ≤ μ`, then every
continuous static viscosity subsolution of `H(x, Du) - μ ≤ 0` on `ℝⁿ` is `Cμ`-Lipschitz. -/
theorem lipschitzWith_of_isStaticViscositySubsolution_sub {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} {Cμ : NNReal}
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ) u) :
    LipschitzWith Cμ u := by
  refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le hu_cont
    fun x p hp => ?_
  have h := hu_sub.le_zero trivial hp
  exact hCμ x p (by linarith)

/-! ### Item 3: Remark 2.40 (punctured-space subsolutions are global subsolutions) -/

/-- **Remark 2.40** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 1524–1533): for `n > 0` and `H` satisfying `IsCoerciveStaticHamiltonian H`
and convex in `p`, every Lipschitz static viscosity subsolution of `H(x, Du) - μ ≤ 0` on
`ℝⁿ \ {y}` is a global static viscosity subsolution on `ℝⁿ`. -/
theorem isStaticViscositySubsolution_of_punctured {n : ℕ} (hn : 0 < n) {K : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {y : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith K u)
    (hu_sub : IsStaticViscositySubsolution (Set.univ \ {y}) (fun x _ p => H x p - μ) u) :
    IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ) u := by
  let H' : E n → E n → ℝ := fun x p => H x p - μ
  have hH'_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H' x p| ≤ M := by
    intro R hR
    obtain ⟨M, hM⟩ := isCoerciveStaticHamiltonian_bdd hH R hR
    refine ⟨M + |μ|, fun x p hp => ?_⟩
    calc
      |H x p - μ| ≤ |H x p| + |μ| := abs_sub _ _
      _ ≤ M + |μ| := by linarith [hM x p hp]
  have hH'_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H')
      (Set.univ ×ˢ Metric.ball (0 : E n) R) := by
    intro R hR
    have hsub : UniformContinuous (fun r : ℝ => r - μ) :=
      uniformContinuous_id.sub uniformContinuous_const
    exact hsub.comp_uniformContinuousOn (hH.uc_ball R hR)
  have hH'_conv : ∀ x, ConvexOn ℝ Set.univ (H' x) := by
    intro x
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    have hc := (hH_conv x).2 (Set.mem_univ a) (Set.mem_univ b) hs ht hst
    dsimp only [H']
    simp only [smul_eq_mul] at hc ⊢
    have hlin : s * μ + t * μ = μ := by
      calc s * μ + t * μ = (s + t) * μ := by ring
      _ = 1 * μ := by rw [hst]
      _ = μ := one_mul _
    linarith
  have hne : volume ({y} : Set (E n)) = 0 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact measure_singleton y
  have hae_ne : ∀ᵐ x ∂volume, x ≠ y := by
    rw [ae_iff]
    simpa using hne
  have hae : ∀ᵐ x ∂volume, (0 : ℝ) * u x + H' x (gradient u x) ≤ 0 := by
    filter_upwards [hu.ae_differentiableAt, hae_ne] with x hdx hxy
    simp only [zero_mul, zero_add, H']
    exact staticViscositySubsolution_le_zero_of_differentiableAt hu_sub ⟨trivial, hxy⟩ hdx
  have hglobal :=
    (isStaticViscositySubsolution_iff_ae_of_convex hH'_bdd hH'_uc hH'_conv hu).mpr hae
  intro x _ p hp
  have h := hglobal x trivial p hp
  simpa [H'] using h

/-! ### Item 4: Finiteness of `m_μ(x, y)` and Corollary 2.41 -/

/-- **Finiteness of `m_μ(x, y)`** (Tran, Definition 2.44, `chapter2-HJ.tex`, lines 1621–1627):
under `IsCoerciveStaticHamiltonian H`, `{v(x) - v(y) | v ∈ globalLipschitzSubsolutions H μ}` is
bounded above for every `x, y ∈ ℝⁿ`. -/
theorem metricSubsolution_bddAbove {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H) (x y : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x - v y) ''
      globalLipschitzSubsolutions H μ) := by
  obtain ⟨Cμ, hCμ⟩ := hH.exists_norm_le_of_le μ
  refine ⟨(Cμ : ℝ) * dist x y, ?_⟩
  rintro _ ⟨v, ⟨⟨_, hv_lip0⟩, hv_sub⟩, rfl⟩
  have hv_lip : LipschitzWith Cμ v :=
    lipschitzWith_of_isStaticViscositySubsolution_sub hCμ hv_lip0.continuous hv_sub
  have hd := lipschitzWith_iff_dist_le_mul.mp hv_lip x y
  rw [Real.dist_eq] at hd
  exact (abs_le.mp hd).2

/-- **Corollary 2.41** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`cor: m-mu`, `chapter2-HJ.tex`, lines 1536–1543): for `n > 0` and `H` coercive and convex in `p`,
`m_μ(x, y)` equals the supremum of `u(x)` over Lipschitz static viscosity subsolutions of
`H(·, Du) = μ` on `ℝⁿ \ {y}` vanishing at `y` (Definition 2.38). -/
theorem metricSubsolution_eq_sSup_punctured {n : ℕ} (hn : 0 < n)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (x y : EuclideanSpace ℝ (Fin n)) :
    metricSubsolution H μ x y =
      sSup ((fun u : EuclideanSpace ℝ (Fin n) → ℝ => u x) ''
        {u | (∃ K : NNReal, LipschitzWith K u) ∧ u y = 0 ∧
          IsStaticViscositySubsolution (Set.univ \ {y}) (fun z _ p => H z p - μ) u}) := by
  dsimp only [metricSubsolution]
  congr 1
  ext r
  constructor
  · rintro ⟨v, ⟨⟨K, hv_lip⟩, hv_sub⟩, rfl⟩
    refine ⟨fun z => v z - v y, ⟨⟨K, ?_⟩, sub_self (v y), ?_⟩, rfl⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      simpa [Real.dist_eq] using lipschitzWith_iff_dist_le_mul.mp hv_lip a b
    · exact isStaticViscositySubsolution_sub_const
        ((isStaticViscositySubsolution_iff_of_isOpen (isOpen_univ.sdiff isClosed_singleton)).2
          fun z _ p hp => hv_sub.le_zero trivial hp)
  · rintro ⟨u, ⟨⟨K, hu_lip⟩, hu_y, hu_sub⟩, rfl⟩
    have hu_global := isStaticViscositySubsolution_of_punctured hn hH hH_conv hu_lip hu_sub
    exact ⟨u, ⟨⟨K, hu_lip⟩, hu_global⟩, by simp [hu_y]⟩

/-! ### Item 5: Properties of `x ↦ m_μ(x, y)` -/

/-- **`m_μ(y, y) = 0`** (Tran, Theorem 2.39 & Theorem 2.45(i), `chapter2-HJ.tex`,
lines 1515, 1649). -/
theorem metricSubsolution_self {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    metricSubsolution H μ y y = 0 := by
  obtain ⟨v₀, hv₀⟩ := hμ
  dsimp only [metricSubsolution]
  have hset : ((fun v : E n → ℝ => v y - v y) '' globalLipschitzSubsolutions H μ) = {0} := by
    ext r
    simp only [mem_image, sub_self, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨v₀, hv₀, rfl⟩
  rw [hset, csSup_singleton]

/-- **`x ↦ m_μ(x, y)` is `C_μ`-Lipschitz** (Tran, Theorem 2.39 proof, `chapter2-HJ.tex`,
lines 1514–1518). -/
theorem metricSubsolution_lipschitzWith {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} {Cμ : NNReal}
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ))
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith Cμ (fun x => metricSubsolution H μ x y) := by
  obtain ⟨v₀, hv₀⟩ := hμ
  have hbdd : ∀ x : E n,
      BddAbove ((fun v : E n → ℝ => v x - v y) '' globalLipschitzSubsolutions H μ) := by
    intro x
    refine ⟨(Cμ : ℝ) * dist x y, ?_⟩
    rintro _ ⟨v, ⟨⟨_, hv_lip0⟩, hv_sub⟩, rfl⟩
    have hv_lip := lipschitzWith_of_isStaticViscositySubsolution_sub hCμ hv_lip0.continuous hv_sub
    have hd := lipschitzWith_iff_dist_le_mul.mp hv_lip x y
    rw [Real.dist_eq] at hd
    exact (abs_le.mp hd).2
  have hle : ∀ a b : E n,
      metricSubsolution H μ a y - metricSubsolution H μ b y ≤ (Cμ : ℝ) * dist a b := by
    intro a b
    have hne : ((fun v : E n → ℝ => v a - v y) '' globalLipschitzSubsolutions H μ).Nonempty :=
      ⟨v₀ a - v₀ y, v₀, hv₀, rfl⟩
    have hsup : metricSubsolution H μ a y ≤ metricSubsolution H μ b y + (Cμ : ℝ) * dist a b := by
      refine csSup_le hne ?_
      rintro _ ⟨v, hv, rfl⟩
      have hv_lip := lipschitzWith_of_isStaticViscositySubsolution_sub hCμ
        hv.1.choose_spec.continuous hv.2
      have hvb : v b - v y ≤ metricSubsolution H μ b y := le_csSup (hbdd b) ⟨v, hv, rfl⟩
      have hd := lipschitzWith_iff_dist_le_mul.mp hv_lip a b
      rw [Real.dist_eq] at hd
      linarith [(abs_le.mp hd).2]
    linarith
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, hle a b⟩
  have hsym := hle b a
  rw [dist_comm] at hsym
  linarith

/-- **`m_μ(x, y) ≤ C_μ dist x y`** (Tran, Theorem 2.39 proof, `chapter2-HJ.tex`,
lines 1515–1518). -/
theorem metricSubsolution_le_mul_dist {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} {Cμ : NNReal}
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ))
    (hμ : μ ∈ admissibleSubsolutionLevels H) (x y : EuclideanSpace ℝ (Fin n)) :
    metricSubsolution H μ x y ≤ (Cμ : ℝ) * dist x y := by
  have hlip := metricSubsolution_lipschitzWith hCμ hμ y
  have hd := lipschitzWith_iff_dist_le_mul.mp hlip x y
  rw [Real.dist_eq, metricSubsolution_self hμ y, sub_zero] at hd
  exact (abs_le.mp hd).2

/-- **`x ↦ m_μ(x, y)` is a global static viscosity subsolution of `H(x, Du) = μ` on `ℝⁿ`**
(Tran, Corollary 2.41, `chapter2-HJ.tex`, line 1542; via Lemma 1.29 `StaticSupremum`). -/
theorem metricSubsolution_isStaticViscositySubsolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ)
      (fun x => metricSubsolution H μ x y) := by
  obtain ⟨v₀, hv₀⟩ := hμ
  obtain ⟨Cμ, hCμ⟩ := hH.exists_norm_le_of_le μ
  have hH_cont := isCoerciveStaticHamiltonian_continuous_uncurry hH
  let ℱ : Set (E n → ℝ) := (fun v : E n → ℝ => fun x => v x - v y) ''
    globalLipschitzSubsolutions H μ
  have hℱ_eq : (fun x => sSup ((fun w : E n → ℝ => w x) '' ℱ)) =
      fun x => metricSubsolution H μ x y := by
    ext x
    dsimp only [metricSubsolution, ℱ]
    congr 1
    ext r
    simp only [mem_image, exists_exists_and_eq_and]
  have hF_cont : ContinuousOn
      (fun q : E n × ℝ × E n => H q.1 q.2.2 - μ)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
    have h1 : Continuous (fun q : E n × ℝ × E n => H q.1 q.2.2) :=
      hH_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (h1.sub continuous_const).continuousOn
  have hu_cont : ContinuousOn (fun x => sSup ((fun w : E n → ℝ => w x) '' ℱ)) Set.univ := by
    rw [hℱ_eq]
    exact (metricSubsolution_lipschitzWith hCμ ⟨v₀, hv₀⟩ y).continuous.continuousOn
  have hsub := isStaticViscositySubsolution_sSup isOpen_univ hF_cont
    (ℱ := ℱ)
    ⟨fun x => v₀ x - v₀ y, v₀, hv₀, rfl⟩
    (by
      rintro _ ⟨v, ⟨⟨_, hv_lip⟩, _⟩, rfl⟩
      exact (hv_lip.continuous.sub continuous_const).continuousOn)
    (by
      rintro _ ⟨v, ⟨_, hv_sub⟩, rfl⟩
      exact isStaticViscositySubsolution_sub_const hv_sub)
    (fun x _ => by
      have himg : ((fun w : E n → ℝ => w x) '' ℱ) =
          ((fun v : E n → ℝ => v x - v y) '' globalLipschitzSubsolutions H μ) := by
        ext r
        simp only [mem_image, ℱ, exists_exists_and_eq_and]
      rw [himg]
      exact metricSubsolution_bddAbove hH x y)
    hu_cont
  rwa [hℱ_eq] at hsub

/-! ### Theorems 2.39 and 2.45(i): the solution property away from the vertex -/

/-- **`x ↦ m_μ(x, y)` is Lipschitz** (Tran, Theorem 2.39, `chapter2-HJ.tex`, lines 1498–1518):
for a coercive `H` and an admissible level `μ`, the bound `C_μ` of the book's proof exists, so
`x ↦ m_μ(x, y)` is Lipschitz with no constant given in advance. -/
theorem metricSubsolution_exists_lipschitzWith {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ K : NNReal, LipschitzWith K (fun x => metricSubsolution H μ x y) := by
  obtain ⟨Cμ, hCμ⟩ := hH.exists_norm_le_of_le μ
  exact ⟨Cμ, metricSubsolution_lipschitzWith hCμ hμ y⟩

/-- **Supersolution property of `m_μ(·, y)` away from the vertex** (Tran, Theorem 2.39 and
Theorem 2.45(i), `chapter2-HJ.tex`, lines 1498–1522 and 1638–1656): for a coercive `H` and an
admissible level `μ`, `x ↦ m_μ(x, y)` is a static viscosity supersolution of `H(x, Du) = μ` in
`ℝⁿ \ {y}`. The proof is the book's Perron method: if a `C¹` function `φ` touched `m_μ(·, y)`
strictly from below at `x₀ ≠ y` with `H(x₀, Dφ(x₀)) < μ`, then `max(m_μ(·, y), φ + ε)` on a small
ball around `x₀` avoiding `y`, and `m_μ(·, y)` outside it, would be a global Lipschitz subsolution
vanishing at `y` and exceeding `m_μ(x₀, y)` at `x₀`. -/
theorem metricSubsolution_isStaticViscositySupersolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    IsStaticViscositySupersolution (Set.univ \ {y}) (fun x _ p => H x p - μ)
      (fun x => metricSubsolution H μ x y) := by
  obtain ⟨Cμ, hCμ⟩ := hH.exists_norm_le_of_le μ
  set u : E n → ℝ := fun x => metricSubsolution H μ x y with hu_def
  have hu_lip : LipschitzWith Cμ u := metricSubsolution_lipschitzWith hCμ hμ y
  have hu_cont : Continuous u := hu_lip.continuous
  have hu_sub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ) u :=
    metricSubsolution_isStaticViscositySubsolution hH hμ y
  have hu_y : u y = 0 := metricSubsolution_self hμ y
  have hH_cont : Continuous (Function.uncurry H) :=
    isCoerciveStaticHamiltonian_continuous_uncurry hH
  have hΩ : IsOpen (Set.univ \ {y} : Set (E n)) := isOpen_univ.sdiff isClosed_singleton
  rw [isStaticViscositySupersolution_iff_contDiff_strictLocalMin hΩ hu_cont.continuousOn]
  intro φ₀ hφ₀ x₀ hx₀ hstrict
  have hx₀y : x₀ ≠ y := fun h => hx₀.2 h
  by_contra hnot
  push Not at hnot
  beta_reduce at hnot
  -- Shift `φ₀` so that `φ x₀ = u x₀` and `φ < u` near `x₀`, away from `x₀`
  let φ : E n → ℝ := fun z => φ₀ z + (u x₀ - φ₀ x₀)
  have hφ_cd : ContDiff ℝ 1 φ := hφ₀.add contDiff_const
  have hφ_x₀ : φ x₀ = u x₀ := by simp [φ]
  have hφ_grad : ∀ z, gradient φ z = gradient φ₀ z := fun z => by
    have hfd : fderiv ℝ φ z = fderiv ℝ φ₀ z := by simp [φ]
    simp [gradient, hfd]
  have hφ_neg : H x₀ (gradient φ x₀) < μ := by
    rw [hφ_grad x₀]; linarith
  have hφ_strict : ∀ᶠ z in 𝓝[≠] x₀, φ z < u z := by
    filter_upwards [hstrict] with z hz
    dsimp only [φ]
    linarith
  rw [eventually_nhdsWithin_iff] at hφ_strict
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hφ_strict
  let η : ℝ := μ - H x₀ (gradient φ x₀)
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hgrad_cont : Continuous (gradient φ) := by
    have hfd : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv one_ne_zero
    exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp hfd
  have hpde_cont : Continuous (fun z => H z (gradient φ z)) :=
    hH_cont.comp (continuous_id.prodMk hgrad_cont)
  have h_ev : ∀ᶠ z in 𝓝 x₀, H z (gradient φ z) < μ - η / 2 :=
    hpde_cont.continuousAt.eventually (Iio_mem_nhds (by dsimp [η]; linarith))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp h_ev
  have hdy : 0 < dist x₀ y := dist_pos.mpr hx₀y
  let r : ℝ := min (min (r₀ / 2) (r₁ / 2)) (dist x₀ y / 2)
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hr₀_pos) (half_pos hr₁_pos)) (half_pos hdy)
  have hcb_lt_r₀ : ∀ z ∈ closedBall x₀ r, dist z x₀ < r₀ := fun z hz =>
    lt_of_le_of_lt (mem_closedBall.mp hz) (lt_of_le_of_lt ((min_le_left _ _).trans
      (min_le_left _ _)) (half_lt_self hr₀_pos))
  have hcb_lt_r₁ : ∀ z ∈ closedBall x₀ r, dist z x₀ < r₁ := fun z hz =>
    lt_of_le_of_lt (mem_closedBall.mp hz) (lt_of_le_of_lt ((min_le_left _ _).trans
      (min_le_right _ _)) (half_lt_self hr₁_pos))
  have hy_out : y ∉ closedBall x₀ r := by
    rw [mem_closedBall, dist_comm]
    have : r ≤ dist x₀ y / 2 := min_le_right _ _
    linarith
  -- Positive gap on the sphere (vacuous when `n = 0`)
  obtain ⟨δ_S, hδ_S_pos, hδ_S⟩ : ∃ δ_S > 0, ∀ z ∈ sphere x₀ r, φ z + δ_S < u z := by
    by_cases hs : (sphere x₀ r).Nonempty
    · have hcont_diff : ContinuousOn (fun z => u z - φ z) (sphere x₀ r) :=
        (hu_cont.sub hφ_cd.continuous).continuousOn
      obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := (isCompact_sphere x₀ r).exists_isMinOn hs hcont_diff
      have hy₁_ne : y₁ ≠ x₀ := by
        intro heq
        have : dist y₁ x₀ = r := mem_sphere.mp hy₁_mem
        rw [heq, dist_self] at this
        linarith
      have hy₁_pos : 0 < u y₁ - φ y₁ := by
        have := hr₀ (hcb_lt_r₀ y₁ (sphere_subset_closedBall hy₁_mem)) hy₁_ne
        linarith
      refine ⟨(u y₁ - φ y₁) / 2, half_pos hy₁_pos, fun z hz => ?_⟩
      have hle : u y₁ - φ y₁ ≤ u z - φ z := hy₁_min hz
      linarith
    · exact ⟨1, one_pos, fun z hz => False.elim (hs ⟨z, hz⟩)⟩
  let ε : ℝ := δ_S
  have hε_pos : 0 < ε := hδ_S_pos
  have hgrad_le : ∀ z ∈ closedBall x₀ r, ‖gradient φ z‖ ≤ (Cμ : ℝ) := fun z hz =>
    hCμ z (gradient φ z) (by linarith [hr₁ (hcb_lt_r₁ z hz)])
  classical
  let ubar : E n → ℝ := fun z => if z ∈ ball x₀ r then max (u z) (φ z + ε / 2) else u z
  have hsphere_lt : ∀ z ∈ sphere x₀ r, φ z + ε / 2 < u z := fun z hz => by
    linarith [hδ_S z hz]
  have hubar_eq_max_cb : ∀ z ∈ closedBall x₀ r, ubar z = max (u z) (φ z + ε / 2) := by
    intro z hz
    dsimp only [ubar]
    by_cases hzb : z ∈ ball x₀ r
    · simp only [hzb, ↓reduceIte]
    · simp only [hzb, ↓reduceIte]
      have hzs : z ∈ sphere x₀ r := by
        rw [mem_sphere]
        have h1 : dist z x₀ ≤ r := mem_closedBall.mp hz
        have h2 : ¬ dist z x₀ < r := by simpa [mem_ball] using hzb
        linarith
      exact (max_eq_left (hsphere_lt z hzs).le).symm
  have hubar_lip : LipschitzWith Cμ ubar := by
    have hφ_lip_cb : LipschitzOnWith Cμ (fun z => φ z + ε / 2) (closedBall x₀ r) := by
      refine (convex_closedBall x₀ r).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun z _ => (hφ_cd.differentiable one_ne_zero z).add_const (ε / 2)) fun z hz => ?_
      have hfd : fderiv ℝ (fun w => φ w + ε / 2) z = fderiv ℝ φ z :=
        ((hφ_cd.differentiable one_ne_zero z).hasFDerivAt.add_const (ε / 2)).fderiv
      rw [hfd, ← NNReal.coe_le_coe, coe_nnnorm]
      have hnorm_eq : ‖fderiv ℝ φ z‖ = ‖gradient φ z‖ := by
        rw [gradient, LinearIsometryEquiv.norm_map]
      rw [hnorm_eq]
      exact hgrad_le z hz
    have hmax_lip_cb : LipschitzOnWith Cμ ubar (closedBall x₀ r) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a ha b hb
      rw [hubar_eq_max_cb a ha, hubar_eq_max_cb b hb]
      have h1 : dist (u a) (u b) ≤ (Cμ : ℝ) * dist a b :=
        lipschitzWith_iff_dist_le_mul.mp hu_lip a b
      have h2 : dist (φ a + ε / 2) (φ b + ε / 2) ≤ (Cμ : ℝ) * dist a b :=
        lipschitzOnWith_iff_dist_le_mul.mp hφ_lip_cb a ha b hb
      rw [Real.dist_eq] at h1 h2 ⊢
      rw [abs_le] at h1 h2 ⊢
      rcases le_total (u a) (φ a + ε / 2) with ha' | ha' <;>
        rcases le_total (u b) (φ b + ε / 2) with hb' | hb' <;>
        simp only [max_eq_left, max_eq_right, ha', hb'] <;>
        constructor <;> linarith
    have hout_lip : LipschitzOnWith Cμ ubar (ball x₀ r)ᶜ := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a ha b hb
      have ha' : ubar a = u a := by
        have hna : a ∉ ball x₀ r := ha
        simp only [ubar, hna, ↓reduceIte]
      have hb' : ubar b = u b := by
        have hnb : b ∉ ball x₀ r := hb
        simp only [ubar, hnb, ↓reduceIte]
      rw [ha', hb']
      exact lipschitzWith_iff_dist_le_mul.mp hu_lip a b
    exact lipschitzWith_of_lipschitzOn_closedBall_and_compl hmax_lip_cb hout_lip
  have hubar_sub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ) ubar := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro z _ p hp
    by_cases hzb : z ∈ ball x₀ r
    · have heq : ubar =ᶠ[𝓝 z] fun w => max (u w) (φ w + ε / 2) := by
        filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
        simp only [ubar, hw, ↓reduceIte]
      rw [frechetSuperdiff_congr_eventuallyEq heq] at hp
      have hφ_sub : IsStaticViscositySubsolution (ball x₀ r) (fun x _ p => H x p - μ)
          (fun w => φ w + ε / 2) := by
        refine isStaticViscositySubsolution_of_contDiffOn isOpen_ball
          (hφ_cd.add contDiff_const).contDiffOn fun w hw => ?_
        have hgrad_w : gradient (fun v => φ v + ε / 2) w = gradient φ w := by
          have hfd : fderiv ℝ (fun v => φ v + ε / 2) w = fderiv ℝ φ w :=
            ((hφ_cd.differentiable one_ne_zero w).hasFDerivAt.add_const (ε / 2)).fderiv
          simp [gradient, hfd]
        rw [hgrad_w]
        have := hr₁ (hcb_lt_r₁ w (ball_subset_closedBall hw))
        linarith
      have hu_sub_ball : IsStaticViscositySubsolution (ball x₀ r) (fun x _ p => H x p - μ) u :=
        (isStaticViscositySubsolution_iff_of_isOpen isOpen_ball).2
          fun w _ q hq => (isStaticViscositySubsolution_iff_of_isOpen isOpen_univ).1 hu_sub
            w trivial q hq
      have hmax_sub := isStaticViscositySubsolution_max hu_sub_ball hφ_sub
      exact (isStaticViscositySubsolution_iff_of_isOpen isOpen_ball).1 hmax_sub z hzb p hp
    · have heq : ubar =ᶠ[𝓝 z] u := by
        by_cases hzcb : z ∈ closedBall x₀ r
        · have hzs : z ∈ sphere x₀ r := by
            rw [mem_sphere]
            have h1 : dist z x₀ ≤ r := mem_closedBall.mp hzcb
            have h2 : ¬ dist z x₀ < r := by simpa [mem_ball] using hzb
            linarith
          have hlt_z : φ z + ε / 2 < u z := hsphere_lt z hzs
          have hcont_sub : Continuous (fun w => u w - (φ w + ε / 2)) :=
            hu_cont.sub (hφ_cd.continuous.add continuous_const)
          have hnhds : ∀ᶠ w in 𝓝 z, φ w + ε / 2 < u w := by
            have := hcont_sub.continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr hlt_z))
            filter_upwards [this] with w hw
            linarith [hw]
          filter_upwards [hnhds] with w hw
          dsimp only [ubar]
          split_ifs
          · exact max_eq_left hw.le
          · rfl
        · have hopen : IsOpen (closedBall x₀ r)ᶜ := isClosed_closedBall.isOpen_compl
          filter_upwards [hopen.mem_nhds hzcb] with w hw
          have hwb : w ∉ ball x₀ r := fun h => hw (ball_subset_closedBall h)
          simp only [ubar, hwb, ↓reduceIte]
      rw [frechetSuperdiff_congr_eventuallyEq heq] at hp
      exact (isStaticViscositySubsolution_iff_of_isOpen isOpen_univ).1 hu_sub z trivial p hp
  have hubar_mem : ubar ∈ globalLipschitzSubsolutions H μ := ⟨⟨Cμ, hubar_lip⟩, hubar_sub⟩
  have hle : ubar x₀ - ubar y ≤ metricSubsolution H μ x₀ y :=
    le_csSup (metricSubsolution_bddAbove hH x₀ y) ⟨ubar, hubar_mem, rfl⟩
  have hubar_y : ubar y = 0 := by
    have hyb : y ∉ ball x₀ r := fun h => hy_out (ball_subset_closedBall h)
    simp only [ubar, hyb, ↓reduceIte]
    exact hu_y
  have hubar_x₀ : ubar x₀ = u x₀ + ε / 2 := by
    dsimp only [ubar]
    simp only [mem_ball_self hr_pos, ↓reduceIte, hφ_x₀]
    exact max_eq_right (by linarith)
  have : u x₀ = metricSubsolution H μ x₀ y := rfl
  linarith

/-- **Theorem 2.45(i)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: properties of metric problem`, `chapter2-HJ.tex`, lines 1638–1656, with the proof of
Theorem 2.39 at lines 1504–1522): for a coercive `H` and an admissible level `μ`, and every
`y ∈ ℝⁿ`, `x ↦ m_μ(x, y)` is Lipschitz, vanishes at `y`, and is a static viscosity solution of
`H(x, Du) = μ` in `ℝⁿ \ {y}`. Its maximality among Lipschitz subsolutions vanishing at `y` is
`metricSubsolution_eq_sSup_punctured`. -/
theorem metricSubsolution_isStaticViscositySolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    (∃ K : NNReal, LipschitzWith K (fun x => metricSubsolution H μ x y)) ∧
      metricSubsolution H μ y y = 0 ∧
      IsStaticViscositySolution (Set.univ \ {y}) (fun x _ p => H x p - μ)
        (fun x => metricSubsolution H μ x y) := by
  refine ⟨metricSubsolution_exists_lipschitzWith hH hμ y, metricSubsolution_self hμ y, ?_, ?_⟩
  · intro x hx p hp
    have hΩ : IsOpen (Set.univ \ {y} : Set (E n)) := isOpen_univ.sdiff isClosed_singleton
    rw [frechetSuperdiffWithin_eq_of_mem_nhds (hΩ.mem_nhds hx)] at hp
    exact (isStaticViscositySubsolution_iff_of_isOpen isOpen_univ).1
      (metricSubsolution_isStaticViscositySubsolution hH hμ y) x trivial p hp
  · exact metricSubsolution_isStaticViscositySupersolution hH hμ y

/-- **Theorem 2.39** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: maximal subsolution m-mu`, `chapter2-HJ.tex`, lines 1498–1522): for a coercive `H` and an
admissible level `μ`, the maximal subsolution `m_μ` is Lipschitz, `m_μ(0) = 0`, and `m_μ` is a
static viscosity solution of `H(x, Du) = μ` in `ℝⁿ \ {0}`. -/
theorem maximalSubsolution_isStaticViscositySolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H) :
    (∃ K : NNReal, LipschitzWith K (maximalSubsolution H μ)) ∧
      maximalSubsolution H μ 0 = 0 ∧
      IsStaticViscositySolution (Set.univ \ {0}) (fun x _ p => H x p - μ)
        (maximalSubsolution H μ) :=
  metricSubsolution_isStaticViscositySolution hH hμ 0

/-! ### Item 6: Theorem 2.45(ii) (triangle inequality, lines 1648–1681) -/

/-- **Theorem 2.45(ii) (Triangle inequality for `m_μ`)** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, label `thm: properties of metric problem`, `eq: triangle ineq`,
`chapter2-HJ.tex`, lines 1648–1681):
`m_μ(x, z) ≤ m_μ(x, y) + m_μ(y, z)` for all `x, y, z ∈ ℝⁿ`. -/
theorem metricSubsolution_triangle {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    metricSubsolution H μ x z ≤ metricSubsolution H μ x y + metricSubsolution H μ y z := by
  obtain ⟨Cμ, hCμ⟩ := hH.exists_norm_le_of_le μ
  let w : E n → ℝ := fun a => metricSubsolution H μ a z - metricSubsolution H μ y z
  have hw_lip : LipschitzWith Cμ w := by
    have hlip := metricSubsolution_lipschitzWith hCμ hμ z
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simpa [w, Real.dist_eq] using lipschitzWith_iff_dist_le_mul.mp hlip a b
  have hw_sub : IsStaticViscositySubsolution Set.univ (fun a _ p => H a p - μ) w :=
    isStaticViscositySubsolution_sub_const (metricSubsolution_isStaticViscositySubsolution hH hμ z)
  have hw_mem : w ∈ globalLipschitzSubsolutions H μ := ⟨⟨Cμ, hw_lip⟩, hw_sub⟩
  have hle : w x - w y ≤ metricSubsolution H μ x y :=
    le_csSup (metricSubsolution_bddAbove hH x y) ⟨w, hw_mem, rfl⟩
  have hwy : w y = 0 := sub_self _
  rw [hwy, sub_zero] at hle
  dsimp only [w] at hle
  linarith

end PDEBase.HamiltonJacobi
