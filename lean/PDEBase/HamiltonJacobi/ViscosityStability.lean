/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StrictLocalMaxStability
import PDEBase.Spec.HamiltonJacobi.Viscosity
import PDEBase.HamiltonJacobi.ViscosityOpen
import PDEBase.HamiltonJacobi.ViscosityBasics

/-!
# Stability of Viscosity Solutions under Locally Uniform Convergence

This file formalizes Theorem 1.17 (`Stability for Cauchy`, `chapter1-HJ.tex`, lines 772–789;
proof lines 791–807) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, for
the library's viscosity solution definitions (`PDEBase.Spec.HamiltonJacobi.Viscosity`).

## Relation to `StrictExtremaStability.lean` and differences from the book

* `PDEBase.HamiltonJacobi.StrictExtremaStability` proves Lemma 1.12 on `EuclideanSpace ℝ (Fin n)`
  for globally continuous functions with global `TendstoLocallyUniformly`. Here space-time is
  `ℝ × EuclideanSpace ℝ (Fin d)` and `u_k → u` locally uniformly on the open set `I ×ˢ Set.univ`,
  so we prove the corresponding open-set space-time version
  `exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime` in this file.
* Tran's Theorem 1.17 bundles the initial condition `u_k(x, 0) = u_{0,k}(x)` and the regularity
  class of the solutions into the notion of viscosity solution. In Lean4MFG those are kept outside
  `IsViscositySubsolution`, `IsViscositySupersolution`, and `IsViscositySolution`, so the stability
  theorems require no hypothesis on the regularity class of the limit `u` (continuity of `u` on
  `I ×ˢ Set.univ` follows from locally uniform convergence of continuous `u_k`).
* The Hamiltonians `H_k` may depend on time `t` as well as `(x, p)`, with `H_k → H` locally
  uniformly in all variables `(t, x, p)` and `H` continuous.

## Main declarations

* `PDEBase.HamiltonJacobi.exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime`:
  open-set space-time form of Tran Lemma 1.12.
* `PDEBase.HamiltonJacobi.isViscositySubsolution_of_tendstoLocallyUniformly`:
  Tran Theorem 1.17 for viscosity subsolutions.
* `PDEBase.HamiltonJacobi.isViscositySupersolution_of_tendstoLocallyUniformly`:
  Tran Theorem 1.17 for viscosity supersolutions.
* `PDEBase.HamiltonJacobi.isViscositySolution_of_tendstoLocallyUniformly`:
  Tran Theorem 1.17 for viscosity solutions.
-/

set_option autoImplicit false

open Filter Topology Metric Set

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Space-time open-set form of Lemma 1.12 -/

/-- **Stability of strict local maxima on space-time** (open-set space-time form of Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Lemma 1.12, `chapter1-HJ.tex`,
lines 624–629):

If `I ⊆ ℝ` is open, `u k : ℝ × ℝ^d → ℝ` are continuous on `I ×ˢ Set.univ` and converge locally
uniformly on `I ×ˢ Set.univ` to `v`, `φ` is continuous, and `v - φ` has a strict local maximum at
`(t₀, x₀) ∈ I ×ˢ Set.univ`, then there exist a strictly increasing sequence `σ : ℕ → ℕ` and points
`z m ∈ I ×ˢ Set.univ` converging to `(t₀, x₀)` such that `u (σ m) - φ` has a local maximum at
`z m` for every `m`. -/
theorem exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {u : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {v φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu_cont : ∀ k, ContinuousOn (u k) (I ×ˢ Set.univ))
    (hφ_cont : Continuous φ)
    (htend : TendstoLocallyUniformlyOn u v atTop (I ×ˢ Set.univ))
    (hstrict : ∀ᶠ z in 𝓝[≠] (t₀, x₀), v z - φ z < v (t₀, x₀) - φ (t₀, x₀)) :
    ∃ (σ : ℕ → ℕ) (z : ℕ → ℝ × EuclideanSpace ℝ (Fin d)),
      StrictMono σ ∧
      (∀ m, (z m).1 ∈ I) ∧
      (∀ m, IsLocalMax (fun y => u (σ m) y - φ y) (z m)) ∧
      Tendsto z atTop (𝓝 (t₀, x₀)) := by
  obtain ⟨σ, z, hσ, hz_mem, hz_max, hz_tend⟩ :=
    exists_isLocalMax_subseq_tendsto_of_strictLocalMax_on (hI.prod isOpen_univ)
      (Set.mk_mem_prod ht₀ (Set.mem_univ x₀)) hu_cont hφ_cont.continuousOn htend hstrict
  exact ⟨σ, z, hσ, fun m => (hz_mem m).1, hz_max, hz_tend⟩

/-! ### Helper lemmas for locally uniform convergence and negation -/

private theorem tendsto_comp_of_tendstoLocallyUniformly {α : Type*} [TopologicalSpace α]
    {Fk : ℕ → α → ℝ} {F : α → ℝ} {σ : ℕ → ℕ} {q : ℕ → α} {q₀ : α}
    (hF_cont : Continuous F)
    (hF_tend : TendstoLocallyUniformly Fk F atTop)
    (hσ : Tendsto σ atTop atTop)
    (hq : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun m => Fk (σ m) (q m)) atTop (𝓝 (F q₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t, ht_nhds, ht_unif⟩ :=
    Metric.tendstoLocallyUniformly_iff.mp hF_tend (ε / 2) (half_pos hε) q₀
  have hN_σ : ∀ᶠ m in atTop, ∀ y ∈ t, dist (F y) (Fk (σ m) y) < ε / 2 :=
    hσ.eventually ht_unif
  have hq_t : ∀ᶠ m in atTop, q m ∈ t := hq.eventually ht_nhds
  have hFq : ∀ᶠ m in atTop, dist (F (q m)) (F q₀) < ε / 2 :=
    Metric.tendsto_nhds.mp (hF_cont.continuousAt.tendsto.comp hq) (ε / 2) (half_pos hε)
  have hall : ∀ᶠ m in atTop, dist (Fk (σ m) (q m)) (F q₀) < ε := by
    filter_upwards [hN_σ, hq_t, hFq] with m hm1 hm2 hm3
    have h1 : dist (Fk (σ m) (q m)) (F (q m)) < ε / 2 := by
      rw [dist_comm]
      exact hm1 (q m) hm2
    linarith [dist_triangle (Fk (σ m) (q m)) (F (q m)) (F q₀)]
  exact Filter.eventually_atTop.mp hall

/-! ### Stability of viscosity subsolutions, supersolutions, and solutions (Theorem 1.17) -/

/-- **Stability of viscosity subsolutions** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 1.17, label `Stability for Cauchy`, `chapter1-HJ.tex`, lines 772–789;
proof lines 791–807):

Let `I ⊆ ℝ` be open. If `H_k → H` locally uniformly in all variables `(t, x, p)` with `H`
continuous, `u_k` are continuous on `I ×ˢ Set.univ` and converge locally uniformly on
`I ×ˢ Set.univ` to `u`, and each `u_k` is a viscosity subsolution for `H_k` on `I ×ˢ Set.univ`,
then `u` is a viscosity subsolution for `H` on `I ×ˢ Set.univ`.

In Lean4MFG, initial conditions and global regularity classes are kept outside the interior PDE
predicate `IsViscositySubsolution`, so no hypothesis on the regularity class of the limit `u` is
needed (continuity of `u` on `I ×ˢ Set.univ` follows from locally uniform convergence of the
continuous functions `u_k`). -/
theorem isViscositySubsolution_of_tendstoLocallyUniformly {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {Hk : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2))
    (hH_tend : TendstoLocallyUniformly
      (fun k (q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) =>
        Hk k q.1 q.2.1 q.2.2)
      (fun q => H q.1 q.2.1 q.2.2) atTop)
    (hu_cont : ∀ k, ContinuousOn (uk k) (I ×ˢ Set.univ))
    (hu_tend : TendstoLocallyUniformlyOn uk u atTop (I ×ˢ Set.univ))
    (hsub : ∀ k, IsViscositySubsolution I (Hk k) (uk k)) :
    IsViscositySubsolution I H u := by
  intro φ hφ t₀ ht₀ x₀ hmax
  replace hmax := (isLocalMaxOn_prod_univ_iff hI ht₀ x₀).mp hmax
  -- Step 1: replace φ by ψ(t, x) = φ(t, x) + (t - t₀)^2 + ‖x - x₀‖^2 so the maximum is strict
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => φ z + (z.1 - t₀) ^ 2 + ‖z.2 - x₀‖ ^ 2
  have h1_cd : ContDiff ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1 - t₀) ^ 2) :=
    (contDiff_fst.sub contDiff_const).pow 2
  have h2_cd : ContDiff ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖z.2 - x₀‖ ^ 2) :=
    (contDiff_snd.sub contDiff_const).norm_sq ℝ
  have hψ_cd : ContDiff ℝ 1 ψ := (hφ.add h1_cd).add h2_cd
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  have hd1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1 - t₀) ^ 2)
      (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (t₀, x₀) := by
    have hsub1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.1 - t₀)
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) (t₀, x₀) :=
      hasFDerivAt_fst.sub_const t₀
    simpa [sub_self] using hsub1.pow 2
  have hd2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖z.2 - x₀‖ ^ 2)
      (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (t₀, x₀) := by
    have hsub2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.2 - x₀)
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) (t₀, x₀) :=
      hasFDerivAt_snd.sub_const x₀
    simpa [sub_self] using hsub2.norm_sq
  have hfd_ψ : fderiv ℝ ψ (t₀, x₀) = fderiv ℝ φ (t₀, x₀) := by
    have hfd_φ : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (t₀, x₀) :=
      (hφ.differentiable one_ne_zero (t₀, x₀)).hasFDerivAt
    simpa using ((hfd_φ.fun_add hd1).fun_add hd2).fderiv
  have hstrict : ∀ᶠ z in 𝓝[≠] (t₀, x₀), u z - ψ z < u (t₀, x₀) - ψ (t₀, x₀) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hmax] with z hz hne
    have hquad_pos : 0 < (z.1 - t₀) ^ 2 + ‖z.2 - x₀‖ ^ 2 := by
      by_cases h1 : z.1 = t₀
      · have h2 : z.2 ≠ x₀ := fun h2 => hne (Prod.ext h1 h2)
        have hpos : 0 < ‖z.2 - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h2))
        linarith [sq_nonneg (z.1 - t₀)]
      · have hpos : 0 < (z.1 - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
        linarith [sq_nonneg ‖z.2 - x₀‖]
    have hψ₀ : ψ (t₀, x₀) = φ (t₀, x₀) := by simp [ψ]
    dsimp only [ψ] at *
    linarith
  -- Step 2: apply the space-time strict-maximum stability lemma
  obtain ⟨σ, z, hσ_strict, hz_I, hz_max, hz_tend⟩ :=
    exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime
      hI ht₀ hu_cont hψ_cont hu_tend hstrict
  -- Step 3: evaluate the viscosity subsolution inequality for u_{σ m} at z m
  have hineq : ∀ m,
      fderiv ℝ ψ (z m) (1, 0) +
        Hk (σ m) (z m).1 (z m).2 ((fderiv ℝ ψ (z m)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0 := fun m =>
    hsub (σ m) ψ hψ_cd (z m).1 (hz_I m) (z m).2 ((hz_max m).isLocalMaxOn _)
  -- Step 4: pass to the limit m → ∞
  have hfd_cont : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv one_ne_zero
  have hfd_tend : Tendsto (fun m => fderiv ℝ ψ (z m)) atTop (𝓝 (fderiv ℝ ψ (t₀, x₀))) :=
    hfd_cont.continuousAt.tendsto.comp hz_tend
  have htime_tend : Tendsto (fun m => fderiv ℝ ψ (z m) (1, 0)) atTop
      (𝓝 (fderiv ℝ ψ (t₀, x₀) (1, 0))) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.tendsto _
      |>.comp hfd_tend
  let inrCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hspace_tend : Tendsto (fun m => (fderiv ℝ ψ (z m)).comp inrCLM) atTop
      (𝓝 ((fderiv ℝ ψ (t₀, x₀)).comp inrCLM)) := by
    have hcomp_cont : Continuous (fun L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ =>
        L.comp inrCLM) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip inrCLM |>.continuous
    exact hcomp_cont.continuousAt.tendsto.comp hfd_tend
  have hq_tend : Tendsto (fun m => ((z m).1, (z m).2, (fderiv ℝ ψ (z m)).comp inrCLM)) atTop
      (𝓝 (t₀, x₀, (fderiv ℝ ψ (t₀, x₀)).comp inrCLM)) :=
    (continuous_fst.continuousAt.tendsto.comp hz_tend).prodMk_nhds
      ((continuous_snd.continuousAt.tendsto.comp hz_tend).prodMk_nhds hspace_tend)
  have hH_val_tend : Tendsto
      (fun m => Hk (σ m) (z m).1 (z m).2 ((fderiv ℝ ψ (z m)).comp inrCLM)) atTop
      (𝓝 (H t₀ x₀ ((fderiv ℝ ψ (t₀, x₀)).comp inrCLM))) :=
    tendsto_comp_of_tendstoLocallyUniformly hH_cont hH_tend hσ_strict.tendsto_atTop hq_tend
  have hsum_tend : Tendsto
      (fun m => fderiv ℝ ψ (z m) (1, 0) +
        Hk (σ m) (z m).1 (z m).2 ((fderiv ℝ ψ (z m)).comp inrCLM)) atTop
      (𝓝 (fderiv ℝ ψ (t₀, x₀) (1, 0) +
        H t₀ x₀ ((fderiv ℝ ψ (t₀, x₀)).comp inrCLM))) :=
    htime_tend.add hH_val_tend
  have hlim : fderiv ℝ ψ (t₀, x₀) (1, 0) +
      H t₀ x₀ ((fderiv ℝ ψ (t₀, x₀)).comp inrCLM) ≤ 0 :=
    le_of_tendsto hsum_tend (Eventually.of_forall hineq)
  simpa only [hfd_ψ, inrCLM] using hlim

/-- **Stability of viscosity supersolutions** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 1.17, label `Stability for Cauchy`, `chapter1-HJ.tex`, lines 772–789;
proof lines 791–807):

Under the same convergence and continuity hypotheses as
`isViscositySubsolution_of_tendstoLocallyUniformly`, if each `u_k` is a viscosity supersolution
for `H_k` on `I ×ˢ Set.univ`, then `u` is a viscosity supersolution for `H` on `I ×ˢ Set.univ`.

Reduced to the subsolution theorem via negation `u ↦ -u`, `H(t, x, p) ↦ -H(t, x, -p)`. -/
theorem isViscositySupersolution_of_tendstoLocallyUniformly {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {Hk : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2))
    (hH_tend : TendstoLocallyUniformly
      (fun k (q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) =>
        Hk k q.1 q.2.1 q.2.2)
      (fun q => H q.1 q.2.1 q.2.2) atTop)
    (hu_cont : ∀ k, ContinuousOn (uk k) (I ×ˢ Set.univ))
    (hu_tend : TendstoLocallyUniformlyOn uk u atTop (I ×ˢ Set.univ))
    (hsup : ∀ k, IsViscositySupersolution I (Hk k) (uk k)) :
    IsViscositySupersolution I H u := by
  rw [isViscositySupersolution_iff_neg]
  let g : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →
      ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun q => (q.1, q.2.1, -q.2.2)
  have hg_cont : Continuous g :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd).neg)
  have hH_neg_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) => -H q.1 q.2.1 (-q.2.2)) :=
    (hH_cont.comp hg_cont).neg
  have hH_neg_tend : TendstoLocallyUniformly
      (fun k (q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) =>
        -Hk k q.1 q.2.1 (-q.2.2))
      (fun q => -H q.1 q.2.1 (-q.2.2)) atTop := by
    rw [Metric.tendstoLocallyUniformly_iff] at hH_tend ⊢
    intro ε hε q₀
    obtain ⟨t, ht_nhds, ht_ev⟩ := hH_tend ε hε (g q₀)
    refine ⟨g ⁻¹' t, hg_cont.continuousAt.preimage_mem_nhds ht_nhds, ?_⟩
    filter_upwards [ht_ev] with k hk q hq
    simpa [g, dist_neg_neg] using hk (g q) hq
  have hu_neg_cont : ∀ k, ContinuousOn (-uk k) (I ×ˢ Set.univ) :=
    fun k => (hu_cont k).neg
  have hu_neg_tend : TendstoLocallyUniformlyOn (fun k => -uk k) (-u) atTop (I ×ˢ Set.univ) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hu_tend ⊢
    intro ε hε z hz
    obtain ⟨t, ht_nhds, ht_ev⟩ := hu_tend ε hε z hz
    refine ⟨t, ht_nhds, ?_⟩
    filter_upwards [ht_ev] with k hk y hy
    simpa [Pi.neg_apply, dist_neg_neg] using hk y hy
  have hsub_neg : ∀ k, IsViscositySubsolution I (fun t x p => -Hk k t x (-p)) (-uk k) :=
    fun k => (isViscositySupersolution_iff_neg I (Hk k) (uk k)).mp (hsup k)
  exact isViscositySubsolution_of_tendstoLocallyUniformly hI hH_neg_cont hH_neg_tend
    hu_neg_cont hu_neg_tend hsub_neg

/-- **Stability of viscosity solutions** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 1.17, label `Stability for Cauchy`, `chapter1-HJ.tex`, lines 772–789;
proof lines 791–807):

Let `I ⊆ ℝ` be open. If `H_k → H` locally uniformly in all variables `(t, x, p)` with `H`
continuous, `u_k` are continuous on `I ×ˢ Set.univ` and converge locally uniformly on
`I ×ˢ Set.univ` to `u`, and each `u_k` is a viscosity solution for `H_k` on `I ×ˢ Set.univ`,
then `u` is a viscosity solution for `H` on `I ×ˢ Set.univ`. -/
theorem isViscositySolution_of_tendstoLocallyUniformly {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {Hk : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2))
    (hH_tend : TendstoLocallyUniformly
      (fun k (q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) =>
        Hk k q.1 q.2.1 q.2.2)
      (fun q => H q.1 q.2.1 q.2.2) atTop)
    (hu_cont : ∀ k, ContinuousOn (uk k) (I ×ˢ Set.univ))
    (hu_tend : TendstoLocallyUniformlyOn uk u atTop (I ×ˢ Set.univ))
    (hsol : ∀ k, IsViscositySolution I (Hk k) (uk k)) :
    IsViscositySolution I H u :=
  ⟨isViscositySubsolution_of_tendstoLocallyUniformly hI hH_cont hH_tend hu_cont hu_tend
      fun k => (hsol k).1,
    isViscositySupersolution_of_tendstoLocallyUniformly hI hH_cont hH_tend hu_cont hu_tend
      fun k => (hsol k).2⟩

end PDEBase.HamiltonJacobi
