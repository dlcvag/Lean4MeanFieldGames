/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.EffectiveHamiltonianFormulas
import PDEBase.HamiltonJacobi.ConvexSubsolutions

/-!
# The effective Hamiltonian for convex Hamiltonians

This file formalizes Section 4.4 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-periodic.tex`): for `H` with `IsPeriodicCoerciveHamiltonian H` and
`p ↦ H(y, p)` convex for every `y`,

* Theorem 4.13, the inf-max formula (statement lines 908–915, proof lines 918–966):
  `H̄(p) = inf_φ max_y H(y, p + Dφ(y))` over periodic `C¹` functions `φ`;
* Theorem 4.14 (lines 973–977, proof 979–995): `H̄` is convex;
* Corollary 4.15 (lines 999–1006): `H̄(p)` is the least `c` for which some Lipschitz periodic `v`
  has `H(y, p + Dv(y)) ≤ c` almost everywhere;
* Theorem 4.18 (lines 1170–1174, proof 1175–1182): if `H(y, ·)` is also even, so is `H̄`;
* Lemma 4.21 (lines 1207–1211, proof 1214–1234): for `H(y, p) = ½|p|² − V(y)` with `V`
  continuous, periodic and `min V = 0`, `min H̄ = 0`, attained at `0`.

The torus is not used: periodic functions on `ℝⁿ`, as in `CellProblem.lean`.

## Proof outline (the book's)

* `H̄(p) ≤ max_y H(y, p + Dφ(y))` is Theorem 4.11, since a `C¹` function with
  `H(y, p + Dφ) ≤ c` is a classical, hence viscosity, subsolution at level `c`.
* For the converse the book mollifies a Lipschitz cell solution `v` (which satisfies
  `H(y, p + Dv) = H̄(p)` almost everywhere) and uses Jensen's inequality, as in Theorem 2.32
  (`isStaticViscositySubsolution_iff_ae_of_convex`); the mollifier is periodic, so the
  mollification is. The Jensen step is `convexOn_map_gradient_mollify_modulus_le`.
* Convexity is the convex combination of two almost-optimal test functions.
* Corollary 4.15 is Theorem 2.32 applied to Theorem 4.11.
* Evenness is the substitution `φ ↦ -φ`.
* Lemma 4.21: `φ = 0` gives `H̄(0) ≤ 0`; a Lipschitz cell solution satisfies the equation almost
  everywhere, hence at points arbitrarily close to a zero of `V`, which gives `H̄(p) ≥ 0`.

## Main declarations

* `IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_le_of_contDiff`: `≤` of Theorem 4.13.
* `IsPeriodicCoerciveHamiltonian.isGLB_effectiveHamiltonian`: Theorem 4.13.
* `IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_eq_iInf_iSup`: Theorem 4.13, with the
  maximum written as a supremum.
* `IsPeriodicCoerciveHamiltonian.convexOn_effectiveHamiltonian`: Theorem 4.14.
* `IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian_ae`: Corollary 4.15.
* `IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_neg`: Theorem 4.18.
* `effectiveHamiltonian_half_sq_sub`: Lemma 4.21.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Lp AnalysisBase.Sobolev
open scoped NNReal Convolution RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The modulus of continuity of `H` in `y`, uniform in `y` and in `q` in a ball, shifted by `p`. -/
private lemma exists_modulus {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : Eu n) (K ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ x y q : Eu n, ‖y‖ ≤ r → ‖q‖ ≤ K →
      |H (x - y) (p + q) - H x (p + q)| ≤ ε := by
  have huc := uniformContinuousOn_of_periodic_fst hH.continuous hH.periodic (K + ‖p‖)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ / 2, half_pos hδ, fun x y q hy hq => ?_⟩
  have hqm : p + q ∈ closedBall (0 : Eu n) (K + ‖p‖) := by
    rw [mem_closedBall_zero_iff]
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

/-- Translating the argument of a convex function and subtracting a constant keeps it convex. -/
lemma convexOn_shift {n : ℕ} {f : Eu n → ℝ} (hf : ConvexOn ℝ univ f) (p : Eu n)
    (c : ℝ) : ConvexOn ℝ univ (fun q => f (p + q) - c) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have h := hf.2 (mem_univ (p + a)) (mem_univ (p + b)) hs ht hst
  have e : s • (p + a) + t • (p + b) = p + (s • a + t • b) :=
    calc s • (p + a) + t • (p + b) = (s • p + t • p) + (s • a + t • b) := by
          simp only [smul_add]; abel
      _ = p + (s • a + t • b) := by rw [← add_smul, hst, one_smul]
  rw [e] at h
  have hc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  simp only [smul_eq_mul] at h ⊢
  nlinarith

/-- Theorem 2.32 for the cell Hamiltonian `q ↦ H(y, p + q) - c`, with `λ = 0`: a Lipschitz `v`
is a viscosity subsolution of `H(y, p + Dv) ≤ c` iff it is one almost everywhere. -/
private lemma isSubsolution_iff_ae {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ univ (H y)) (p : Eu n)
    (c : ℝ) {K : ℝ≥0} {v : Eu n → ℝ} (hv : LipschitzWith K v) :
    IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v ↔
      ∀ᵐ y ∂volume, H y (p + gradient v y) - c ≤ 0 := by
  have hbdd : ∀ R > 0, ∃ M, ∀ x (q : Eu n), ‖q‖ < R → |H x (p + q) - c| ≤ M := by
    intro R _
    obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH (R + ‖p‖)
    refine ⟨B + |c|, fun x q hq => ?_⟩
    have h1 := abs_le.1 (hB x (p + q) (by have := norm_add_le p q; linarith))
    have h2 := abs_le.1 (le_refl |c|)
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

/-! ### The `≤` half of Theorem 4.13 -/

/-- **The `≤` half of Theorem 4.13** (Tran, `sup-inf formula`, `chapter-periodic.tex`, proof lines
918–923): if a `C¹` periodic `φ` has `H(y, p + Dφ(y)) ≤ c` for all `y`, then `H̄(p) ≤ c`. A `C¹`
function is a classical, hence viscosity, subsolution, and Theorem 4.11 applies. -/
theorem IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_le_of_contDiff {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφp : IsPeriodic φ) {c : ℝ}
    (hc : ∀ y, H y (p + gradient φ y) ≤ c) : effectiveHamiltonian hH p ≤ c :=
  (hH.isLeast_effectiveHamiltonian p).2
    ⟨φ, hφ.continuous, hφp,
      isStaticViscositySubsolution_of_contDiffOn isOpen_univ hφ.contDiffOn
        fun y _ => sub_nonpos.2 (hc y)⟩

/-! ### Mollification of a Lipschitz periodic almost-everywhere subsolution -/

/-- **The mollification step of Theorem 4.13** (Tran, `chapter-periodic.tex`, proof lines
937–966): if a Lipschitz periodic `v` satisfies `H(y, p + Dv(y)) ≤ c` almost everywhere and `H` is
convex in the momentum, then for each `ε > 0` there is a smooth periodic `w` with
`H(y, p + Dw(y)) ≤ c + ε` for all `y`. The function `w` is the mollification of `v`; the
estimate is Jensen's inequality, `convexOn_map_gradient_mollify_modulus_le`. -/
theorem IsPeriodicCoerciveHamiltonian.exists_smooth_periodic_subsolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) {c : ℝ} {K : ℝ≥0} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : LipschitzWith K v) (hvp : IsPeriodic v)
    (hae : ∀ᵐ y ∂MeasureTheory.volume, H y (p + gradient v y) ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ IsPeriodic w ∧
      ∀ y, H y (p + gradient w y) ≤ c + ε := by
  obtain ⟨r, hr, hmod⟩ := exists_modulus hH p K ε hε
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH (‖p‖ + K)
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) (bumpKernel (volume : Measure (Eu n)) r hr) :=
    bumpKernel_contDiff (volume : Measure (Eu n)) r hr
  have hρ_nn := bumpKernel_nonneg (volume : Measure (Eu n)) r hr
  have hρ_supp := tsupport_bumpKernel (volume : Measure (Eu n)) r hr
  have hρ_int := integral_bumpKernel (volume : Measure (Eu n)) r hr
  have hρ_comp := hasCompactSupport_bumpKernel (volume : Measure (Eu n)) r hr
  generalize bumpKernel (volume : Measure (Eu n)) r hr = ρ at *
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by simp)
  have hconvol : ∀ z, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) z =
      ∫ y, ρ y * v (z - y) := fun z => by simp [convolution_def]
  refine ⟨ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v,
    contDiff_mollify_lipschitz hv hρ_cd hρ_supp, ?_, fun x => ?_⟩
  · intro k x
    rw [hconvol, hconvol]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [add_sub_right_comm, hvp k (x - y)]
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
        (hH.continuous.comp_aestronglyMeasurable hpair_asm)) ?_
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

/-- A Lipschitz periodic cell solution is mollified into a smooth periodic function that is an
almost-optimal test function: for each `ε > 0` there is a smooth periodic `φ` with
`H(y, p + Dφ(y)) ≤ H̄(p) + ε` for all `y`. -/
theorem IsPeriodicCoerciveHamiltonian.exists_smooth_periodic_effective {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ IsPeriodic φ ∧
      ∀ y, H y (p + gradient φ y) ≤ effectiveHamiltonian hH p + ε := by
  obtain ⟨c, v, K, hL, hP, -, hs⟩ := hH.exists_lipschitz_cell_solution p
  have hc : effectiveHamiltonian hH p = c :=
    effectiveHamiltonian_eq_of_isCellConstant hH p ⟨v, hL.continuous, hP, hs⟩
  have hae := (isSubsolution_iff_ae hH hconv p c hL).mp hs.1
  rw [hc]
  exact hH.exists_smooth_periodic_subsolution hconv p hL hP
    (by filter_upwards [hae] with y hy; linarith) hε

/-! ### Theorem 4.13: the inf-max formula -/

/-- **Theorem 4.13, the inf-max formula** (Tran, `sup-inf formula`, `chapter-periodic.tex`,
statement lines 908–915, proof lines 918–966): for convex `H`, `H̄(p)` is the infimum, over `C¹`
periodic `φ`, of the maximum of `H(y, p + Dφ(y))`. The maximum over `y` is expressed as the set of
upper bounds `c` of `y ↦ H(y, p + Dφ(y))`, so the infimum is that of the maxima and neither the
set nor the infimum is a junk value (`IsGLB` says `H̄(p)` is the greatest lower bound; the set is
nonempty, as `φ = 0` shows). `effectiveHamiltonian_eq_iInf_iSup` states it with `⨅` and `⨆`. -/
theorem IsPeriodicCoerciveHamiltonian.isGLB_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) :
    IsGLB {c : ℝ | ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ ∧ IsPeriodic φ ∧
      ∀ y, H y (p + gradient φ y) ≤ c} (effectiveHamiltonian hH p) := by
  refine ⟨?_, ?_⟩
  · rintro c ⟨φ, hφ, hφp, hc⟩
    exact hH.effectiveHamiltonian_le_of_contDiff p hφ hφp hc
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨φ, hφ, hφp, hφc⟩ := hH.exists_smooth_periodic_effective hconv p hε
    exact hb ⟨φ, hφ.of_le (by simp), hφp, hφc⟩

/-- The gradient of a periodic function is periodic. -/
lemma gradient_periodic {n : ℕ} {φ : Eu n → ℝ} (hφp : IsPeriodic φ) :
    IsPeriodic (gradient φ) := by
  intro k x
  have h : (fun z => φ (z + WithLp.toLp 2 (fun i => (k i : ℝ)))) = φ := funext fun z => hφp k z
  have e := fderiv_comp_add_right (𝕜 := ℝ) (f := φ) (x := x)
    (WithLp.toLp 2 (fun i => (k i : ℝ)))
  rw [h] at e
  simp only [gradient]
  rw [← e]

/-- The gradient of a `C¹` function is continuous. -/
lemma continuous_gradient {n : ℕ} {φ : Eu n → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Eu n)).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

private lemma bddAbove_range_cell {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : Eu n) {φ : Eu n → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφp : IsPeriodic φ) : BddAbove (Set.range fun y => H y (p + gradient φ y)) := by
  have hc : Continuous fun y => H y (p + gradient φ y) :=
    hH.continuous.comp (continuous_id.prodMk (continuous_const.add (continuous_gradient hφ)))
  have hper : IsPeriodic fun y => H y (p + gradient φ y) := by
    intro k x
    simp only
    rw [hH.periodic, gradient_periodic hφp k x]
  exact (isBounded_range_of_periodic hc hper).bddAbove

/-- **Theorem 4.13**, with the maximum written as a supremum (Tran, `sup-inf formula`,
`chapter-periodic.tex`, lines 908–915): `H̄(p) = ⨅ φ, ⨆ y, H(y, p + Dφ(y))` over `C¹` periodic
`φ`. Each supremum is over a bounded set, since `y ↦ H(y, p + Dφ(y))` is continuous and periodic,
so it is the maximum. -/
theorem IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_eq_iInf_iSup {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) :
    effectiveHamiltonian hH p =
      ⨅ φ : {φ : EuclideanSpace ℝ (Fin n) → ℝ // ContDiff ℝ 1 φ ∧ IsPeriodic φ},
        ⨆ y, H y (p + gradient φ.1 y) := by
  have : Nonempty {φ : Eu n → ℝ // ContDiff ℝ 1 φ ∧ IsPeriodic φ} :=
    ⟨⟨fun _ => 0, contDiff_const, fun _ _ => rfl⟩⟩
  refine (IsGLB.ciInf_eq ⟨?_, ?_⟩).symm
  · rintro _ ⟨φ, rfl⟩
    exact hH.effectiveHamiltonian_le_of_contDiff p φ.2.1 φ.2.2
      (fun y => le_ciSup (bddAbove_range_cell hH p φ.2.1 φ.2.2) y)
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨φ, hφ, hφp, hφc⟩ := hH.exists_smooth_periodic_effective hconv p hε
    have h1 : ⨆ y, H y (p + gradient φ y) ≤ effectiveHamiltonian hH p + ε := ciSup_le hφc
    exact (hb ⟨⟨φ, hφ.of_le (by simp), hφp⟩, rfl⟩).trans h1

/-! ### Theorem 4.14: convexity -/

/-- The gradient of a linear combination of two differentiable functions. -/
lemma gradient_comb {n : ℕ} {φ ψ : Eu n → ℝ} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (a b : ℝ) (y : Eu n) :
    gradient (fun y => a * φ y + b * ψ y) y = a • gradient φ y + b • gradient ψ y := by
  have hfd : fderiv ℝ (fun y => a * φ y + b * ψ y) y = a • fderiv ℝ φ y + b • fderiv ℝ ψ y := by
    exact (((hφ y).hasFDerivAt.const_mul a).add ((hψ y).hasFDerivAt.const_mul b)).fderiv
  simp only [gradient, hfd, map_add, map_smul]

/-- **Theorem 4.14** (Tran, `thm: H bar convex`, `chapter-periodic.tex`, statement lines 973–977,
proof lines 979–995): for convex `H`, the effective Hamiltonian is convex. The book writes the
midpoint inequality; the Lean statement is `ConvexOn` on `ℝⁿ`, which for the continuous `H̄` is the
same. The proof takes the convex combination `a φ + b ψ` of almost-optimal test functions, as in
the book, with weights `a, b` in place of `1/2`. -/
theorem IsPeriodicCoerciveHamiltonian.convexOn_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y)) :
    ConvexOn ℝ Set.univ (effectiveHamiltonian hH) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨φ, hφ, hφp, hφc⟩ := hH.exists_smooth_periodic_effective hconv p hε
  obtain ⟨ψ, hψ, hψp, hψc⟩ := hH.exists_smooth_periodic_effective hconv q hε
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hle := hH.effectiveHamiltonian_le_of_contDiff (a • p + b • q)
    (φ := fun y => a * φ y + b * ψ y)
    ((contDiff_const.mul hφ1).add (contDiff_const.mul hψ1))
    (fun k x => by simp only; rw [hφp k x, hψp k x])
    (c := a * (effectiveHamiltonian hH p + ε) + b * (effectiveHamiltonian hH q + ε))
    (fun y => by
      rw [gradient_comb (hφ1.differentiable one_ne_zero) (hψ1.differentiable one_ne_zero) a b y]
      have e : a • p + b • q + (a • gradient φ y + b • gradient ψ y) =
          a • (p + gradient φ y) + b • (q + gradient ψ y) := by
        simp only [smul_add]; abel
      rw [e]
      have := (hconv y).2 (mem_univ (p + gradient φ y)) (mem_univ (q + gradient ψ y)) ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith [hφc y, hψc y])
  simp only [smul_eq_mul]
  nlinarith

/-! ### Corollary 4.15: the almost-everywhere formula -/

/-- **Corollary 4.15** (Tran, `coro: formula H bar a.e.`, `chapter-periodic.tex`, statement lines
999–1006): for convex `H`, `H̄(p)` is the least `c` for which some Lipschitz periodic `v` satisfies
`H(y, p + Dv(y)) ≤ c` almost everywhere. The book writes `inf`; the set is stated with `IsLeast`,
which says the infimum is attained, as the book's proof shows (the Lipschitz cell solution). -/
theorem IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian_ae {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) :
    IsLeast {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, (∃ K : ℝ≥0, LipschitzWith K v) ∧
      IsPeriodic v ∧ ∀ᵐ y ∂MeasureTheory.volume, H y (p + gradient v y) ≤ c}
      (effectiveHamiltonian hH p) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, v, K, hL, hP, -, hs⟩ := hH.exists_lipschitz_cell_solution p
    have hc : effectiveHamiltonian hH p = c :=
      effectiveHamiltonian_eq_of_isCellConstant hH p ⟨v, hL.continuous, hP, hs⟩
    have hae := (isSubsolution_iff_ae hH hconv p c hL).mp hs.1
    rw [hc]
    exact ⟨v, ⟨K, hL⟩, hP, by filter_upwards [hae] with y hy; linarith⟩
  · rintro c ⟨v, ⟨K, hL⟩, hP, hae⟩
    refine (hH.isLeast_effectiveHamiltonian p).2 ⟨v, hL.continuous, hP, ?_⟩
    exact (isSubsolution_iff_ae hH hconv p c hL).mpr
      (by filter_upwards [hae] with y hy; linarith)

/-! ### Theorem 4.18: evenness -/

/-- **Theorem 4.18** (Tran, `chapter-periodic.tex`, statement lines 1170–1174, proof lines
1175–1182): if `H` is convex and `H(y, ·)` is even for every `y`, then `H̄` is even. (That `H̄` is
convex is `convexOn_effectiveHamiltonian`.) -/
theorem IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_neg {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (heven : ∀ y p, H y (-p) = H y p) (p : EuclideanSpace ℝ (Fin n)) :
    effectiveHamiltonian hH (-p) = effectiveHamiltonian hH p := by
  have key : ∀ p : EuclideanSpace ℝ (Fin n),
      effectiveHamiltonian hH (-p) ≤ effectiveHamiltonian hH p := by
    intro p
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨φ, hφ, hφp, hφc⟩ := hH.exists_smooth_periodic_effective hconv p hε
    refine hH.effectiveHamiltonian_le_of_contDiff (-p) (φ := fun y => -φ y)
      (hφ.of_le (by simp)).neg (fun k x => by simp only; rw [hφp k x]) fun y => ?_
    have hg : gradient (fun y => -φ y) y = -gradient φ y := by
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      have hfd : fderiv ℝ (fun y => -φ y) y = -fderiv ℝ φ y :=
        ((hφ1.differentiable one_ne_zero y).hasFDerivAt.neg).fderiv
      simp only [gradient, hfd, map_neg]
    rw [hg, show -p + -gradient φ y = -(p + gradient φ y) by abel, heven]
    exact hφc y
  exact le_antisymm (key p) (by simpa using key (-p))

/-! ### Lemma 4.21: the potential case -/

/-- The mechanical Hamiltonian `½|p|² − V(y)` with `V` continuous and periodic satisfies the
basic assumptions of Chapter 4. -/
theorem isPeriodicCoerciveHamiltonian_half_sq_sub {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : Continuous V) (hVp : IsPeriodic V) :
    IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y) where
  continuous := by
    have h1 : Continuous fun z : Eu n × Eu n => ‖z.2‖ := continuous_norm.comp continuous_snd
    exact (continuous_const.mul (h1.pow 2)).sub (hV.comp continuous_fst)
  periodic k y p := by simp only [hVp k y]
  coercive M := by
    obtain ⟨B, hB⟩ := (isBounded_range_of_periodic hV hVp).subset_closedBall (0 : ℝ)
    have hVB : ∀ y, V y ≤ |B| := fun y => by
      have := hB ⟨y, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self _))
    refine ⟨2 * |M| + 2 * |B| + 1, fun y p hp => ?_⟩
    have h1 : 0 ≤ |M| := abs_nonneg _
    have h2 : 0 ≤ |B| := abs_nonneg _
    have h3 : 2 * |M| + 2 * |B| + 1 ≤ ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    have := hVB y
    have := le_abs_self M
    show 1 / 2 * ‖p‖ ^ 2 - V y ≥ M
    linarith

/-- **Lemma 4.21** (Tran, `lem: flat part H bar`, `chapter-periodic.tex`, statement lines
1207–1211, proof lines 1214–1234): for `H(y, p) = ½|p|² − V(y)` with `V` continuous, periodic and
`min V = 0` (here: `0 ≤ V` and `V y₀ = 0` for some `y₀`), `H̄(0) = 0` and `H̄(p) ≥ 0` for every `p`,
so `min H̄ = 0`, attained at `0`. The proof is the book's: `H̄(0) ≤ 0` from `φ = 0`, and
`H̄(p) ≥ -V(y)` at almost every `y` by Corollary 4.15, hence at points arbitrarily close to `y₀`.
(The book picks differentiability points `y_k → y₀`; an almost-everywhere statement is used
directly.) -/
theorem effectiveHamiltonian_half_sq_sub {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : Continuous V)
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y))
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0) :
    effectiveHamiltonian hH 0 = 0 ∧ ∀ p, 0 ≤ effectiveHamiltonian hH p := by
  have hconv : ∀ y : EuclideanSpace ℝ (Fin n), ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y) := fun y => by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    have h := ((convexOn_univ_norm (E := EuclideanSpace ℝ (Fin n))).pow
      (fun x _ => norm_nonneg x) 2).2 (mem_univ a) (mem_univ b) hs ht hst
    simp only [Pi.pow_apply, smul_eq_mul] at h ⊢
    have hV : s * V y + t * V y = V y := by rw [← add_mul, hst, one_mul]
    nlinarith
  have hpos : ∀ p, 0 ≤ effectiveHamiltonian hH p := by
    intro p
    obtain ⟨⟨v, ⟨K, hL⟩, hP, hae⟩, -⟩ := hH.isLeast_effectiveHamiltonian_ae hconv p
    have hae' : ∀ᵐ y ∂volume, -V y ≤ effectiveHamiltonian hH p := by
      filter_upwards [hae] with y hy
      nlinarith [sq_nonneg ‖p + gradient v y‖]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousAt_iff.1 hV.continuousAt ε hε
    have hex : ∃ y ∈ ball y₀ δ, -V y ≤ effectiveHamiltonian hH p := by
      by_contra hno
      push Not at hno
      have hsub : ball y₀ δ ⊆ {y | ¬ (-V y ≤ effectiveHamiltonian hH p)} :=
        fun y hy => not_le.2 (hno y hy)
      exact (measure_ball_pos volume y₀ hδ).ne' (measure_mono_null hsub (ae_iff.1 hae'))
    obtain ⟨y, hy, hyV⟩ := hex
    have h1 := hVδ hy
    rw [Real.dist_eq, hy₀] at h1
    have := (abs_lt.1 h1).2
    linarith
  refine ⟨le_antisymm ?_ (hpos 0), hpos⟩
  refine hH.effectiveHamiltonian_le_of_contDiff 0 (φ := fun _ => 0) contDiff_const
    (fun _ _ => rfl) fun y => ?_
  simp [hVnn y]

end PDEBase.HamiltonJacobi

end
