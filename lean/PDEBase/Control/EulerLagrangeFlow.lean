/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.Control.LagrangianFlow
import PDEBase.Control.EulerLagrangeGlobal

/-!
# The Euler–Lagrange flow of a periodic Tonelli Lagrangian

Solutions of the four targets of `Challenges.PDEBase.Control.EulerLagrangeFlow`: the properties of
the Euler–Lagrange flow `Φ_t` of lines 314–324 of Chapter 7 of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications* (`chapter-weakkam.tex`) that the book uses without proof:
global existence and uniqueness of the solutions of `eq: EL initial value`, the group law, joint
continuity, and commutation with integer translations.

## Proof outline

Through the Legendre inversion `v = velOfMom L`, a curve `γ` solves the Euler–Lagrange equation
exactly when `(γ, D_vL(γ, γ'))` solves Hamilton's system `z' = elField L z`
(`PDEBase.Control.EulerLagrangeHamiltonian`), whose right-hand side is `C¹` and periodic in `x`.
Energy conservation and the Tonelli growth of `L` bound the momentum on each sublevel set of the
energy, as the book argues, so cutting the field off outside that bound gives a globally Lipschitz
field with the same solutions (`PDEBase.Control.EulerLagrangeGlobal`). Its global solution, from
TauCeti, gives existence, uniqueness, and joint continuity of the flow on the open sublevel sets;
the group law and the periodicity follow from uniqueness.

## Main declarations

* `PDEBase.Control.existsUnique_eulerLagrangeCurve`
* `PDEBase.Control.eulerLagrangeFlow_add`
* `PDEBase.Control.continuous_eulerLagrangeFlow`
* `PDEBase.Control.eulerLagrangeFlow_periodic`
-/

set_option autoImplicit false

open Set Filter Topology

noncomputable section

namespace PDEBase.Control

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- An Euler–Lagrange curve, with its momentum `D_vL(γ, γ')`, solves Hamilton's system. -/
lemma hasDerivAt_momentumCurve (hL : IsPeriodicTonelli L θ) {γ : ℝ → Euc n}
    (hγ : IsEulerLagrangeCurve L γ) (t : ℝ) :
    HasDerivAt (fun s => (γ s, DvL L (γ s) (deriv γ s)))
      (elField L (γ t, DvL L (γ t) (deriv γ t))) t := by
  have h1 : HasDerivAt γ (deriv γ t) t := ((hγ.1.differentiable one_ne_zero) t).hasDerivAt
  have := h1.prodMk (hγ.2 t)
  simpa [elField, velOfMom_DvL' hL] using this

/-- The position of a solution of Hamilton's system is an Euler–Lagrange curve, with velocity
`v(x, p)`. -/
lemma isEulerLagrangeCurve_of_hasDerivAt (hL : IsPeriodicTonelli L θ)
    {ζ : ℝ → Euc n × Euc n} (hζ : ∀ t, HasDerivAt ζ (elField L (ζ t)) t) :
    IsEulerLagrangeCurve L (fun t => (ζ t).1) ∧
      ∀ t, deriv (fun t => (ζ t).1) t = velOfMom L (ζ t).1 (ζ t).2 := by
  have hx : ∀ t, HasDerivAt (fun s => (ζ s).1) (velOfMom L (ζ t).1 (ζ t).2) t := fun t =>
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ζ t)).comp_hasDerivAt t (hζ t)
  have hp : ∀ t, HasDerivAt (fun s => (ζ s).2) (DxL L (ζ t).1 (velOfMom L (ζ t).1 (ζ t).2)) t :=
    fun t => (hasFDerivAt_snd (𝕜 := ℝ) (p := ζ t)).comp_hasDerivAt t (hζ t)
  have hder : ∀ t, deriv (fun t => (ζ t).1) t = velOfMom L (ζ t).1 (ζ t).2 := fun t =>
    (hx t).deriv
  refine ⟨⟨?_, fun t => ?_⟩, hder⟩
  · refine contDiff_one_iff_deriv.mpr ⟨fun t => (hx t).differentiableAt, ?_⟩
    have hcont : Continuous ζ := continuous_iff_continuousAt.2 fun t => (hζ t).continuousAt
    have : deriv (fun t => (ζ t).1) = fun t => velOfMom L (ζ t).1 (ζ t).2 := funext hder
    rw [this]
    exact (contDiff_velOfMom hL).continuous.comp hcont
  · have hfun : (fun s => DvL L ((ζ s).1) (deriv (fun t => (ζ t).1) s)) = fun s => (ζ s).2 := by
      funext s
      rw [hder s, DvL_velOfMom' hL]
    rw [hfun, hder t]
    exact hp t

/-- The initial data of the Euler–Lagrange curve of a solution of Hamilton's system. -/
lemma initial_of_hasDerivAt (hL : IsPeriodicTonelli L θ) {ζ : ℝ → Euc n × Euc n}
    (hζ : ∀ t, HasDerivAt ζ (elField L (ζ t)) t) {x v : Euc n}
    (h0 : ζ 0 = (x, DvL L x v)) :
    (ζ 0).1 = x ∧ deriv (fun t => (ζ t).1) 0 = v := by
  refine ⟨by rw [h0], ?_⟩
  rw [(isEulerLagrangeCurve_of_hasDerivAt hL hζ).2 0, h0]
  exact velOfMom_DvL' hL x v

/-- **Existence and uniqueness of Euler–Lagrange curves** (project lemma for Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, `chapter-weakkam.tex`, the initial value problem
`eq: EL initial value`, lines 314–319, which the book solves on all of `ℝ` without comment): for a
periodic Tonelli Lagrangian `L` and every `(x, v) ∈ ℝⁿ × ℝⁿ` there is exactly one `C¹` curve
`γ : ℝ → ℝⁿ` solving `d/dt D_vL(γ, γ') = D_xL(γ, γ')` with `γ(0) = x` and `γ'(0) = v`. -/
theorem existsUnique_eulerLagrangeCurve {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsEulerLagrangeCurve L γ ∧ γ 0 = z.1 ∧ deriv γ 0 = z.2 := by
  obtain ⟨G, K, hG, h⟩ := exists_global_hamiltonian_flow hL
    (hamOfTonelli L z.1 (DvL L z.1 z.2))
  obtain ⟨hsol, huniq⟩ := h (z.1, DvL L z.1 z.2) le_rfl
  have h0 : AnalysisBase.ODE.Upstream.globalSolution G hG (z.1, DvL L z.1 z.2) 0 =
      (z.1, DvL L z.1 z.2) :=
    AnalysisBase.ODE.Upstream.globalSolution_zero _ _ _
  obtain ⟨hEL, hder⟩ := isEulerLagrangeCurve_of_hasDerivAt hL hsol
  obtain ⟨hi1, hi2⟩ := initial_of_hasDerivAt hL hsol h0
  refine
      ⟨fun t => (AnalysisBase.ODE.Upstream.globalSolution G hG (z.1, DvL L z.1 z.2) t).1, ⟨hEL, hi1,
      hi2⟩, ?_⟩
  rintro γ ⟨hγ, hγ0, hγd⟩
  have hu := huniq (fun s => (γ s, DvL L (γ s) (deriv γ s)))
    (hasDerivAt_momentumCurve hL hγ) (by simp [hγ0, hγd])
  funext t
  exact congrArg (fun w => (w t).1) hu

/-- The flow at time `t` is read off any Euler–Lagrange curve with the given initial data. -/
lemma eulerLagrangeFlow_eq (hL : IsPeriodicTonelli L θ) {γ : ℝ → Euc n}
    (hγ : IsEulerLagrangeCurve L γ) {z : Euc n × Euc n} (h0 : γ 0 = z.1)
    (hd0 : deriv γ 0 = z.2) (t : ℝ) :
    eulerLagrangeFlow L t z = (γ t, deriv γ t) := by
  have hex : ∃ γ : ℝ → Euc n, IsEulerLagrangeCurve L γ ∧ γ 0 = z.1 ∧ deriv γ 0 = z.2 :=
    ⟨γ, hγ, h0, hd0⟩
  unfold eulerLagrangeFlow
  simp only [hex, ↓reduceDIte]
  have := (existsUnique_eulerLagrangeCurve hL z).unique hex.choose_spec ⟨hγ, h0, hd0⟩
  rw [this]

lemma isEulerLagrangeCurve_comp_add_const {γ : ℝ → Euc n} (hγ : IsEulerLagrangeCurve L γ)
    (t : ℝ) : IsEulerLagrangeCurve L (fun r => γ (r + t)) := by
  refine ⟨hγ.1.comp (contDiff_id.add contDiff_const), fun s => ?_⟩
  have hd : ∀ r, deriv (fun r => γ (r + t)) r = deriv γ (r + t) := fun r =>
    deriv_comp_add_const γ t r
  have h := (hγ.2 (s + t)).comp_add_const s t
  have hfun : (fun r => DvL L (γ (r + t)) (deriv (fun r => γ (r + t)) r)) =
      fun r => DvL L (γ (r + t)) (deriv γ (r + t)) := by
    funext r; rw [hd r]
  rw [hfun, hd s]
  exact h

lemma isEulerLagrangeCurve_add_const (hL : IsPeriodicTonelli L θ) {γ : ℝ → Euc n}
    (hγ : IsEulerLagrangeCurve L γ) (k : Fin n → ℤ) :
    IsEulerLagrangeCurve L (fun r => γ r + latVec k) := by
  refine ⟨hγ.1.add contDiff_const, fun s => ?_⟩
  have hd : ∀ r, deriv (fun r => γ r + latVec k) r = deriv γ r := fun r =>
    deriv_add_const _
  have hfun : (fun r => DvL L (γ r + latVec k) (deriv (fun r => γ r + latVec k) r)) =
      fun r => DvL L (γ r) (deriv γ r) := by
    funext r; rw [hd r, DvL_periodic hL]
  rw [hfun, hd s, DxL_periodic hL]
  exact hγ.2 s

/-- **The group law of the Euler–Lagrange flow** (project lemma for Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, `chapter-weakkam.tex`, lines 320–324, used in the proof of
Theorem 7.9 at lines 389–397): for a periodic Tonelli Lagrangian, `Φ_{s+t} = Φ_s ∘ Φ_t`. -/
theorem eulerLagrangeFlow_add {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (s t : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    eulerLagrangeFlow L (s + t) z = eulerLagrangeFlow L s (eulerLagrangeFlow L t z) := by
  obtain ⟨γ, ⟨hγ, h0, hd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL z
  have e1 := eulerLagrangeFlow_eq hL hγ h0 hd0 t
  have e2 := eulerLagrangeFlow_eq hL hγ h0 hd0 (s + t)
  have hshift := isEulerLagrangeCurve_comp_add_const hγ t
  have hdt : ∀ r, deriv (fun r => γ (r + t)) r = deriv γ (r + t) := fun r =>
    deriv_comp_add_const γ t r
  have e3 := eulerLagrangeFlow_eq hL hshift (z := eulerLagrangeFlow L t z)
    (by rw [e1]; simp) (by rw [e1, hdt 0]; simp) s
  rw [e3, e2, hdt s]

/-- **Continuity of the Euler–Lagrange flow** (project lemma for Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, `chapter-weakkam.tex`, lines 320–324): for a periodic Tonelli
Lagrangian, `(t, x, v) ↦ Φ_t(x, v)` is jointly continuous. -/
theorem continuous_eulerLagrangeFlow {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    Continuous (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
      eulerLagrangeFlow L p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₁, z₁⟩
  have hs := isSmooth_zero_of_periodicTonelli hL
  have hVc : Continuous (fun w : Euc n × Euc n => velOfMom L w.1 w.2) :=
    (contDiff_velOfMom hL).continuous
  have hι : Continuous (fun z : Euc n × Euc n => (z.1, DvL L z.1 z.2)) :=
    continuous_fst.prodMk hs.continuous_DvL
  have hLc : Continuous (fun w : Euc n × Euc n => L w.1 (velOfMom L w.1 w.2)) :=
    hL.contDiff.continuous.comp (continuous_fst.prodMk hVc)
  have hH : Continuous (fun w : Euc n × Euc n => hamOfTonelli L w.1 w.2) :=
    (continuous_snd.inner hVc).sub hLc
  set c : ℝ := hamOfTonelli L z₁.1 (DvL L z₁.1 z₁.2) + 1 with hc
  obtain ⟨G, K, hG, h⟩ := exists_global_hamiltonian_flow hL c
  let U : Set (ℝ × (Euc n × Euc n)) :=
    {p | hamOfTonelli L p.2.1 (DvL L p.2.1 p.2.2) < c}
  have hUo : IsOpen U :=
    isOpen_lt ((hH.comp (hι.comp continuous_snd))) continuous_const
  have hmem : (t₁, z₁) ∈ U := by simp [U, hc]
  let Ψ : ℝ × (Euc n × Euc n) → Euc n × Euc n := fun p =>
    ((AnalysisBase.ODE.Upstream.globalSolution G hG (p.2.1, DvL L p.2.1 p.2.2) p.1).1,
      velOfMom L (AnalysisBase.ODE.Upstream.globalSolution G hG (p.2.1, DvL L p.2.1 p.2.2) p.1).1
        (AnalysisBase.ODE.Upstream.globalSolution G hG (p.2.1, DvL L p.2.1 p.2.2) p.1).2)
  have hglob : Continuous (fun p : ℝ × (Euc n × Euc n) =>
      AnalysisBase.ODE.Upstream.globalSolution G hG (p.2.1, DvL L p.2.1 p.2.2) p.1) :=
    (AnalysisBase.ODE.Upstream.continuous_globalSolution G hG).comp
        (continuous_fst.prodMk (hι.comp continuous_snd))
  have hΨ : Continuous Ψ :=
    (hglob.fst).prodMk (hVc.comp hglob)
  have heq : ∀ p ∈ U, eulerLagrangeFlow L p.1 p.2 = Ψ p := by
    rintro ⟨t, x, v⟩ hp
    have hp' : hamOfTonelli L (x, DvL L x v).1 (x, DvL L x v).2 ≤ c := le_of_lt hp
    obtain ⟨hsol, -⟩ := h (x, DvL L x v) hp'
    have h0 : AnalysisBase.ODE.Upstream.globalSolution G hG (x, DvL L x v) 0 = (x, DvL L x v) :=
      AnalysisBase.ODE.Upstream.globalSolution_zero _ _ _
    obtain ⟨hEL, hder⟩ := isEulerLagrangeCurve_of_hasDerivAt hL hsol
    obtain ⟨hi1, hi2⟩ := initial_of_hasDerivAt hL hsol h0
    change eulerLagrangeFlow L t (x, v) = _
    rw [eulerLagrangeFlow_eq hL hEL hi1 hi2 t, hder t]
  exact hΨ.continuousAt.congr
    (Filter.eventually_of_mem (hUo.mem_nhds hmem) fun p hp => (heq p hp).symm)

/-- **The Euler–Lagrange flow commutes with integer translations** (project lemma for Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`, lines 320–324, where
the flow is read on `𝕋ⁿ × ℝⁿ`): for a periodic Tonelli Lagrangian and `k ∈ ℤⁿ`,
`Φ_t(x + k, v) = (x(t) + k, v(t))` where `Φ_t(x, v) = (x(t), v(t))`. So the flow descends to the
torus. -/
theorem eulerLagrangeFlow_periodic {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (k : Fin n → ℤ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    eulerLagrangeFlow L t (z.1 + WithLp.toLp 2 (fun i => (k i : ℝ)), z.2) =
      ((eulerLagrangeFlow L t z).1 + WithLp.toLp 2 (fun i => (k i : ℝ)),
        (eulerLagrangeFlow L t z).2) := by
  obtain ⟨γ, ⟨hγ, h0, hd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL z
  have hk := isEulerLagrangeCurve_add_const hL hγ k
  have hdk : ∀ r, deriv (fun r => γ r + latVec k) r = deriv γ r := fun r => deriv_add_const _
  rw [eulerLagrangeFlow_eq hL hk (z := (z.1 + latVec k, z.2)) (by simp [h0]) (by rw [hdk, hd0]) t,
    eulerLagrangeFlow_eq hL hγ h0 hd0 t, hdk t]

end PDEBase.Control

end
