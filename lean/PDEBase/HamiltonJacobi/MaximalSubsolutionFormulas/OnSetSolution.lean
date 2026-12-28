/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.MaximalSubsolutionFormulas
import PDEBase.HamiltonJacobi.StaticSupremum
import PDEBase.HamiltonJacobi.StaticViscosityTest
import PDEBase.HamiltonJacobi.PerronStatic
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.OnSetBasic

/-!
# The maximal subsolution nonpositive on a closed set is a solution off the set

Theorem 2.52 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter2-HJ.tex`, lines 1950–1956), whose proof "follows exactly that of Theorem 2.39"
(lines 1504–1522). `OnSetBasic` gives the Lipschitz bound; here the supremum of the class is a
subsolution off `K` (stability of subsolutions under suprema) and a supersolution off `K` (the
Perron bump, using that the class is closed under finite maxima).

## Main declarations

* `PDEBase.HamiltonJacobi.constrained_max_mem`: the class is closed under pointwise maxima.
* `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySubsolution`
* `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySupersolution`
* `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySolution_aux`: Theorem 2.52.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

section OnSetSolution

variable {n : ℕ} {H : E n → E n → ℝ} {μ : ℝ} {K : Set (E n)}

/-- The continuity of a coercive Hamiltonian on `ℝⁿ × ℝⁿ`. -/
private lemma continuous_uncurry_of_coercive (hH : IsCoerciveStaticHamiltonian H) :
    Continuous (Function.uncurry H) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x, p⟩
  have hR : 0 < ‖p‖ + 1 := by positivity
  have hopen : IsOpen ((Set.univ : Set (E n)) ×ˢ Metric.ball (0 : E n) (‖p‖ + 1)) :=
    isOpen_univ.prod isOpen_ball
  have hmem : (x, p) ∈ (Set.univ : Set (E n)) ×ˢ Metric.ball (0 : E n) (‖p‖ + 1) :=
    ⟨trivial, by rw [mem_ball_zero_iff]; linarith⟩
  exact (hH.uc_ball (‖p‖ + 1) hR).continuousOn.continuousAt (hopen.mem_nhds hmem)

/-- The pointwise maximum of two functions locally Lipschitz on `s` is locally Lipschitz on `s`. -/
theorem locallyLipschitzOn_max' {s : Set (E n)} {f g : E n → ℝ} (hf : LocallyLipschitzOn s f)
    (hg : LocallyLipschitzOn s g) : LocallyLipschitzOn s (fun x => max (f x) (g x)) := by
  intro z hz
  obtain ⟨C₁, t₁, ht₁, h₁⟩ := hf hz
  obtain ⟨C₂, t₂, ht₂, h₂⟩ := hg hz
  refine ⟨max C₁ C₂, t₁ ∩ t₂, inter_mem ht₁ ht₂, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [Real.dist_eq]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have h := h₁.dist_le_mul a ha.1 b hb.1
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C₁ C₂) dist_nonneg)
  · have h := h₂.dist_le_mul a ha.2 b hb.2
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right C₁ C₂) dist_nonneg)

/-- A function equal near `z` to a function locally Lipschitz on `s` is Lipschitz on a
neighbourhood of `z` in `s`. -/
theorem exists_lipschitzOnWith_of_eventuallyEq {s : Set (E n)} {f g : E n → ℝ}
    (hg : LocallyLipschitzOn s g) {z : E n} (hz : z ∈ s) (hfg : f =ᶠ[𝓝 z] g) :
    ∃ C : ℝ≥0, ∃ t ∈ 𝓝[s] z, LipschitzOnWith C f t := by
  obtain ⟨C, t, ht, hL⟩ := hg hz
  obtain ⟨V, hV, hVfg⟩ := eventually_iff_exists_mem.mp hfg
  refine ⟨C, t ∩ V, inter_mem ht (nhdsWithin_le_nhds hV), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [hVfg a ha.2, hVfg b hb.2]
  exact hL.dist_le_mul a ha.1 b hb.1

/-- **The class is closed under pointwise maxima** (Tran, `chapter2-HJ.tex`, lines 1941–1956). -/
theorem constrained_max_mem {u v : E n → ℝ} (hu : u ∈ constrainedSubsolutions H μ K)
    (hv : v ∈ constrainedSubsolutions H μ K) :
    (fun x => max (u x) (v x)) ∈ constrainedSubsolutions H μ K :=
  ⟨hu.1.max hv.1, locallyLipschitzOn_max' hu.2.1 hv.2.1,
    isStaticViscositySubsolution_max hu.2.2.1 hv.2.2.1,
    fun x hx => max_le (hu.2.2.2 x hx) (hv.2.2.2 x hx)⟩

/-- `m_μ(·, K)` is continuous on `ℝⁿ \ K`. -/
theorem maximalSubsolutionOn_continuousOn {Cμ : ℝ≥0}
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ)) (hK : IsClosed K) (hK_ne : K.Nonempty)
    (hne : (constrainedSubsolutions H μ K).Nonempty) :
    ContinuousOn (maximalSubsolutionOn H μ K) Kᶜ := by
  intro x hx
  have hd : 0 < infDist x K := (hK.notMem_iff_infDist_pos hK_ne).1 hx
  exact ((maximalSubsolutionOn_lipschitzOnWith_ball hCμ hK hK_ne hne hx).continuousOn.continuousAt
    (ball_mem_nhds x (by positivity))).continuousWithinAt

/-- **`m_μ(·, K)` is a subsolution off `K`** (Tran, proof of Theorem 2.39, `chapter2-HJ.tex`,
line 1513, by Lemma 1.29): the supremum of the class of subsolutions is a subsolution. -/
theorem maximalSubsolutionOn_isStaticViscositySubsolution {Cμ : ℝ≥0}
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ)) (hHc : Continuous (Function.uncurry H))
    (hK : IsClosed K) (hK_ne : K.Nonempty) (hne : (constrainedSubsolutions H μ K).Nonempty) :
    IsStaticViscositySubsolution Kᶜ (fun x _ p => H x p - μ) (maximalSubsolutionOn H μ K) := by
  have hF : Continuous (fun q : E n × ℝ × E n => H q.1 q.2.2 - μ) :=
    (hHc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub continuous_const
  exact isStaticViscositySubsolution_sSup hK.isOpen_compl hF.continuousOn hne
    (fun v hv => hv.1.continuousOn) (fun v hv => hv.2.2.1)
    (fun x _ => constrained_bddAbove hCμ hK hK_ne x)
    (maximalSubsolutionOn_continuousOn hCμ hK hK_ne hne)

/-- **`m_μ(·, K)` is a supersolution off `K`** (Tran, proof of Theorem 2.39, `chapter2-HJ.tex`,
lines 1519–1522, for Theorem 2.52): if a `C¹` function `φ` touched `m_μ(·, K)` strictly from below
at `x₀ ∉ K` with `H(x₀, Dφ(x₀)) < μ`, then, on a small ball around `x₀`, the maximum of a member of
the class that exceeds `φ + ε` on the sphere and of `φ + ε` would be a member of the class
exceeding `m_μ(x₀, K)` at `x₀`. -/
theorem maximalSubsolutionOn_isStaticViscositySupersolution {Cμ : ℝ≥0}
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ)) (hHc : Continuous (Function.uncurry H))
    (hK : IsClosed K) (hK_ne : K.Nonempty) (hne : (constrainedSubsolutions H μ K).Nonempty) :
    IsStaticViscositySupersolution Kᶜ (fun x _ p => H x p - μ) (maximalSubsolutionOn H μ K) := by
  set m : E n → ℝ := maximalSubsolutionOn H μ K with hm_def
  have hΩ : IsOpen Kᶜ := hK.isOpen_compl
  have hm_cont : ContinuousOn m Kᶜ := maximalSubsolutionOn_continuousOn hCμ hK hK_ne hne
  rw [isStaticViscositySupersolution_iff_contDiff_strictLocalMin hΩ hm_cont]
  intro φ₀ hφ₀ x₀ hx₀ hstrict
  by_contra hnot
  push Not at hnot
  beta_reduce at hnot
  -- Shift `φ₀` so that `φ x₀ = m x₀` and `φ < m` near `x₀`, away from `x₀`
  let φ : E n → ℝ := fun z => φ₀ z + (m x₀ - φ₀ x₀)
  have hφ_cd : ContDiff ℝ 1 φ := hφ₀.add contDiff_const
  have hφ_x₀ : φ x₀ = m x₀ := by simp [φ]
  have hφ_grad : ∀ z, gradient φ z = gradient φ₀ z := fun z => by
    have hfd : fderiv ℝ φ z = fderiv ℝ φ₀ z := by simp [φ]
    simp [gradient, hfd]
  have hφ_neg : H x₀ (gradient φ x₀) < μ := by
    rw [hφ_grad x₀]; linarith
  have hφ_strict : ∀ᶠ z in 𝓝[≠] x₀, φ z < m z := by
    filter_upwards [hstrict] with z hz
    dsimp only [φ]
    linarith
  rw [eventually_nhdsWithin_iff] at hφ_strict
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hφ_strict
  have hgrad_cont : Continuous (gradient φ) := by
    have hfd : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv one_ne_zero
    exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp hfd
  have hpde_cont : Continuous (fun z => H z (gradient φ z)) :=
    hHc.comp (continuous_id.prodMk hgrad_cont)
  have h_ev : ∀ᶠ z in 𝓝 x₀, H z (gradient φ z) < μ :=
    hpde_cont.continuousAt.eventually (Iio_mem_nhds hφ_neg)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp h_ev
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let r : ℝ := min (min (r₀ / 2) (r₁ / 2)) (r₂ / 2)
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hr₀_pos) (half_pos hr₁_pos)) (half_pos hr₂_pos)
  have hr_le₀ : r < r₀ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
    (half_lt_self hr₀_pos)
  have hr_le₁ : r < r₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
    (half_lt_self hr₁_pos)
  have hr_le₂ : r < r₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos)
  have hcb_sub : closedBall x₀ r ⊆ Kᶜ := fun z hz =>
    hr₂ (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.mp hz) hr_le₂))
  have hball_sub : ball x₀ r ⊆ Kᶜ := ball_subset_closedBall.trans hcb_sub
  -- Positive gap on the sphere (vacuous when `n = 0`)
  obtain ⟨δ_S, hδ_S_pos, hδ_S⟩ : ∃ δ_S > 0, ∀ z ∈ sphere x₀ r, φ z + δ_S < m z := by
    by_cases hs : (sphere x₀ r).Nonempty
    · have hcont_diff : ContinuousOn (fun z => m z - φ z) (sphere x₀ r) :=
        (hm_cont.mono (sphere_subset_closedBall.trans hcb_sub)).sub hφ_cd.continuous.continuousOn
      obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := (isCompact_sphere x₀ r).exists_isMinOn hs hcont_diff
      have hy₁_ne : y₁ ≠ x₀ := by
        intro heq
        have : dist y₁ x₀ = r := mem_sphere.mp hy₁_mem
        rw [heq, dist_self] at this
        linarith
      have hy₁_pos : 0 < m y₁ - φ y₁ := by
        have := hr₀ (show dist y₁ x₀ < r₀ by rw [mem_sphere.mp hy₁_mem]; exact hr_le₀) hy₁_ne
        linarith
      refine ⟨(m y₁ - φ y₁) / 2, half_pos hy₁_pos, fun z hz => ?_⟩
      have hle : m y₁ - φ y₁ ≤ m z - φ z := hy₁_min hz
      linarith
    · exact ⟨1, one_pos, fun z hz => False.elim (hs ⟨z, hz⟩)⟩
  let ε : ℝ := δ_S
  have hε_pos : 0 < ε := hδ_S_pos
  -- A member of the class above `φ + ε / 2` on the whole sphere (finite maxima, by compactness)
  obtain ⟨u, hu_mem, hu_sphere⟩ : ∃ u ∈ constrainedSubsolutions H μ K,
      ∀ z ∈ sphere x₀ r, φ z + ε / 2 < u z := by
    have : Nonempty (constrainedSubsolutions H μ K) := hne.to_subtype
    let U : constrainedSubsolutions H μ K → Set (E n) := fun v => {w | φ w + ε / 2 < v.1 w}
    have hUo : ∀ v, IsOpen (U v) := fun v =>
      isOpen_lt (hφ_cd.continuous.add continuous_const) v.2.1
    have hUcov : sphere x₀ r ⊆ ⋃ v, U v := by
      intro z hz
      have hlt : m z - ε / 2 < m z := by linarith
      obtain ⟨_, ⟨v, hv, rfl⟩, hvz⟩ := exists_lt_of_lt_csSup
        (hne.image (fun v : E n → ℝ => v z))
        (show m z - ε / 2 < sSup ((fun v : E n → ℝ => v z) '' constrainedSubsolutions H μ K)
          from hlt)
      refine mem_iUnion.2 ⟨⟨v, hv⟩, ?_⟩
      have := hδ_S z hz
      change φ z + ε / 2 < v z
      linarith
    have hUdir : Directed (· ⊆ ·) U := by
      intro v₁ v₂
      refine ⟨⟨_, constrained_max_mem v₁.2 v₂.2⟩, fun w hw => ?_, fun w hw => ?_⟩
      · have hw' : φ w + ε / 2 < v₁.1 w := hw
        exact lt_of_lt_of_le hw' (le_max_left _ _)
      · have hw' : φ w + ε / 2 < v₂.1 w := hw
        exact lt_of_lt_of_le hw' (le_max_right _ _)
    obtain ⟨v, hv⟩ := (isCompact_sphere x₀ r).elim_directed_cover U hUo hUcov hUdir
    exact ⟨v.1, v.2, fun z hz => hv hz⟩
  classical
  let ubar : E n → ℝ := fun z => if z ∈ ball x₀ r then max (u z) (φ z + ε / 2) else u z
  have hu_cont : Continuous u := hu_mem.1
  have hubar_ball : ∀ z ∈ ball x₀ r, ubar =ᶠ[𝓝 z] fun w => max (u w) (φ w + ε / 2) := by
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp only [ubar, hw, ↓reduceIte]
  have hubar_out : ∀ z, z ∉ ball x₀ r → ubar =ᶠ[𝓝 z] u := by
    intro z hzb
    by_cases hzcb : z ∈ closedBall x₀ r
    · have hzs : z ∈ sphere x₀ r := by
        rw [mem_sphere]
        have h1 : dist z x₀ ≤ r := mem_closedBall.mp hzcb
        have h2 : ¬ dist z x₀ < r := by simpa [mem_ball] using hzb
        linarith
      have hlt_z : φ z + ε / 2 < u z := hu_sphere z hzs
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
  have hubar_cont : Continuous ubar := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hzb : z ∈ ball x₀ r
    · exact ((hu_cont.max (hφ_cd.continuous.add continuous_const)).continuousAt).congr
        (hubar_ball z hzb).symm
    · exact hu_cont.continuousAt.congr (hubar_out z hzb).symm
  have hφ_lip : LocallyLipschitzOn Kᶜ (fun w => φ w + ε / 2) :=
    ((hφ_cd.add contDiff_const).locallyLipschitz).locallyLipschitzOn
  have hmax_lip : LocallyLipschitzOn Kᶜ (fun w => max (u w) (φ w + ε / 2)) :=
    locallyLipschitzOn_max' hu_mem.2.1 hφ_lip
  have hubar_lip : LocallyLipschitzOn Kᶜ ubar := by
    intro z hz
    by_cases hzb : z ∈ ball x₀ r
    · exact exists_lipschitzOnWith_of_eventuallyEq hmax_lip hz (hubar_ball z hzb)
    · exact exists_lipschitzOnWith_of_eventuallyEq hu_mem.2.1 hz (hubar_out z hzb)
  have hubar_sub : IsStaticViscositySubsolution Kᶜ (fun x _ p => H x p - μ) ubar := by
    rw [isStaticViscositySubsolution_iff_of_isOpen hΩ]
    intro z hz p hp
    by_cases hzb : z ∈ ball x₀ r
    · rw [frechetSuperdiff_congr_eventuallyEq (hubar_ball z hzb)] at hp
      have hφ_sub : IsStaticViscositySubsolution (ball x₀ r) (fun x _ p => H x p - μ)
          (fun w => φ w + ε / 2) := by
        refine isStaticViscositySubsolution_of_contDiffOn isOpen_ball
          (hφ_cd.add contDiff_const).contDiffOn fun w hw => ?_
        have hgrad_w : gradient (fun v => φ v + ε / 2) w = gradient φ w := by
          have hfd : fderiv ℝ (fun v => φ v + ε / 2) w = fderiv ℝ φ w :=
            ((hφ_cd.differentiable one_ne_zero w).hasFDerivAt.add_const (ε / 2)).fderiv
          simp [gradient, hfd]
        rw [hgrad_w]
        have := hr₁ (show dist w x₀ < r₁ from lt_trans (mem_ball.mp hw) hr_le₁)
        linarith
      have hu_sub_ball : IsStaticViscositySubsolution (ball x₀ r) (fun x _ p => H x p - μ) u :=
        (isStaticViscositySubsolution_iff_of_isOpen isOpen_ball).2
          fun w hw q hq => hu_mem.2.2.1.le_zero (hball_sub hw) hq
      have hmax_sub := isStaticViscositySubsolution_max hu_sub_ball hφ_sub
      exact (isStaticViscositySubsolution_iff_of_isOpen isOpen_ball).1 hmax_sub z hzb p hp
    · rw [frechetSuperdiff_congr_eventuallyEq (hubar_out z hzb)] at hp
      exact hu_mem.2.2.1.le_zero hz hp
  have hubar_mem : ubar ∈ constrainedSubsolutions H μ K :=
    ⟨hubar_cont, hubar_lip, hubar_sub, fun x hxK => by
      have hxb : x ∉ ball x₀ r := fun h => hball_sub h hxK
      simp only [ubar, hxb, ↓reduceIte]
      exact hu_mem.2.2.2 x hxK⟩
  have hle : ubar x₀ ≤ m x₀ := le_maximalSubsolutionOn hCμ hK hK_ne hubar_mem x₀
  have hubar_x₀ : m x₀ + ε / 2 ≤ ubar x₀ := by
    dsimp only [ubar]
    simp only [mem_ball_self hr_pos, ↓reduceIte]
    refine le_trans ?_ (le_max_right _ _)
    rw [hφ_x₀]
  linarith

/-- **Theorem 2.52, as a bundle** (Tran, `chapter2-HJ.tex`, lines 1950–1956, with the proof of
Theorem 2.39, lines 1504–1522): for `H` coercive and `K` closed and nonempty, if the class
`constrainedSubsolutions H μ K` is nonempty, then `m_μ(·, K)` is `C_μ`-Lipschitz near each point of
`ℝⁿ \ K`, is a static viscosity solution of `H(x, Du) = μ` there, and is `≤ 0` on `K`. -/
theorem maximalSubsolutionOn_isStaticViscositySolution_aux
    (hH : IsCoerciveStaticHamiltonian H) (hK : IsClosed K) (hK_ne : K.Nonempty)
    (hne : (constrainedSubsolutions H μ K).Nonempty) :
    (∃ C : ℝ≥0, ∀ x ∈ Kᶜ, ∃ t ∈ 𝓝 x, LipschitzOnWith C (maximalSubsolutionOn H μ K) t) ∧
      IsStaticViscositySolution Kᶜ (fun x _ p => H x p - μ) (maximalSubsolutionOn H μ K) ∧
      ∀ x ∈ K, maximalSubsolutionOn H μ K x ≤ 0 := by
  obtain ⟨Cμ, hCμ⟩ := hH.exists_norm_le_of_le μ
  have hHc := continuous_uncurry_of_coercive hH
  refine ⟨⟨Cμ, fun x hx => ?_⟩,
    ⟨maximalSubsolutionOn_isStaticViscositySubsolution hCμ hHc hK hK_ne hne,
      maximalSubsolutionOn_isStaticViscositySupersolution hCμ hHc hK hK_ne hne⟩,
    fun x hx => maximalSubsolutionOn_le hne fun u hu => hu.2.2.2 x hx⟩
  have hd : 0 < infDist x K := (hK.notMem_iff_infDist_pos hK_ne).1 hx
  exact ⟨ball x (infDist x K / 4), ball_mem_nhds x (by positivity),
    maximalSubsolutionOn_lipschitzOnWith_ball hCμ hK hK_ne hne hx⟩

end OnSetSolution

end PDEBase.HamiltonJacobi

end
