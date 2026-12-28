/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.EuclideanLaplacian
import PDEBase.HamiltonJacobi.VanishingViscosity
import PDEBase.Parabolic.ViscousHJCauchyExistence

/-!
# Theorem 1.13 of Tran's book with nothing assumed on the viscous solutions (packet B4b)

Theorem 1.13 (`chapter1-HJ.tex`, lines 659 to 675, proof 677 to 700) of H. V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, assumes that the viscous problems
`u^ε_t + H(Du^ε) = ε Δu^ε`, `u^ε(·, 0) = u₀`, have unique smooth solutions with
`|u^ε_t| + |Du^ε| ≤ C` independent of `ε`.  `exists_vanishing_viscosity_limit`
(`VanishingViscosity.lean`) is that theorem with those solutions and bounds as hypotheses.  Here
the hypotheses are discharged: Theorem 1.25 (`tran_theorem_1_25`, global existence and Bernstein's
bound) provides the solutions, for `H = H(p)`.

## Conversions (small reusable lemmas)

* order of the variables: the stage 2 to 4 solutions are functions of `(x, t)`, the vanishing
  viscosity theorem uses `(t, x)`: `tendstoLocallyUniformlyOn_swap`;
* `H` of the vector or of the covector: the stages use `H(x, p)` with `p` the gradient (a vector),
  the vanishing viscosity theorem uses `H` of the differential `D u (x)` (a covector).  They are
  identified by `rieszSymm` (`gradient f x = rieszSymm n (fderiv ℝ f x)`, `rieszSymm_gradient`):
  `H(x, p) = Hs p` becomes `Hs (rieszSymm n ℓ)`;
* `H(x, p) = Hs p` is a bounded Hamiltonian of class `C³` when `Hs ∈ C³`
  (`isBoundedHamiltonian_pdep`), and `Φ = ½ H² + D_xH · p = ½ Hs²` (`hjPhi_pdep`), so the
  coercivity `IsCoercivePhi` is `|Hs(p)| → ∞` (`isCoercivePhi_pdep`).

## Differences from the book's Theorem 1.13

* the book's `H` is continuous and `u₀ ∈ BUC ∩ Lip`; here `Hs ∈ C³` with `|Hs(p)| → ∞` as
  `|p| → ∞` (the coercivity `½ H² + D_xH · p → ∞` of Theorem 1.25, for `H` independent of `x`)
  and `u₀ ∈ C²` with `u₀`, `Du₀`, `D²u₀` bounded: these are what the existence of the viscous
  solutions needs (`tran_theorem_1_25`).  The conclusion is not weakened;
* the viscous parameters are `ε_k = 1 / (n (k + 2))` (any sequence with `ε_k n < 1`, `ε_k → 0`
  works, `vanishing_viscosity_cauchy`); the book has `ε ∈ (0, 1)`;
* the sequence `ε_j` of the book is `ε_{σ j}`.

## Main declarations

* `vanishing_viscosity_cauchy`: for any sequence `ε_k → 0` with `ε_k n < 1`: the solutions of
  Theorem 1.25 exist, and a subsequence converges locally uniformly to a viscosity solution.
* `tran_theorem_1_13_unconditional`: the same, with the sequence `ε_k = 1/(n (k + 2))`.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open PDEBase.Parabolic

section Conversions

variable {n : ℕ} {Hs : Eucl n → ℝ}

/-- `H(x, p) = Hs(p)` with `Hs ∈ C³` is a bounded Hamiltonian of class `C³`: its derivatives up to
order three on `ℝⁿ × B(0, R)` are those of `Hs` on `B(0, R)` composed with the projection. -/
theorem isBoundedHamiltonian_pdep (hHs : ContDiff ℝ 3 Hs) :
    IsBoundedHamiltonian 3 (fun (_ : Eucl n) (p : Eucl n) => Hs p) := by
  refine ⟨hHs.comp contDiff_snd, fun R => ?_⟩
  have hcomp : ∀ j : ℕ, j ≤ 3 → ∃ C : ℝ, ∀ p : Eucl n, ‖p‖ ≤ R →
      ‖iteratedFDeriv ℝ j Hs p‖ ≤ C := by
    intro j hj
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Eucl n) R).exists_bound_of_continuousOn
      (hHs.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn
    exact ⟨C, fun p hp => hC p (mem_closedBall_zero_iff.mpr hp)⟩
  obtain ⟨C0, h0⟩ := hcomp 0 (by norm_num)
  obtain ⟨C1, h1⟩ := hcomp 1 (by norm_num)
  obtain ⟨C2, h2⟩ := hcomp 2 (by norm_num)
  obtain ⟨C3, h3⟩ := hcomp 3 (by norm_num)
  refine ⟨max (max C0 C1) (max C2 C3), fun x p hp j hj => ?_⟩
  have hsnd : ‖ContinuousLinearMap.snd ℝ (Eucl n) (Eucl n)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using norm_snd_le z)
  have hnorm : ‖iteratedFDeriv ℝ j (hamF (fun (_ : Eucl n) (q : Eucl n) => Hs q)) (x, p)‖ ≤
      ‖iteratedFDeriv ℝ j Hs p‖ := by
    have e : hamF (fun (_ : Eucl n) (q : Eucl n) => Hs q) =
        Hs ∘ (ContinuousLinearMap.snd ℝ (Eucl n) (Eucl n)) := rfl
    rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hHs _ (by exact_mod_cast hj)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _i : Fin j, ‖ContinuousLinearMap.snd ℝ (Eucl n) (Eucl n)‖ ≤ 1 :=
      by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
         exact pow_le_one₀ (norm_nonneg _) hsnd
    simpa using mul_le_mul_of_nonneg_left hprod (norm_nonneg (iteratedFDeriv ℝ j Hs p))
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl
  · exact (hnorm.trans (h0 p hp)).trans (le_max_of_le_left (le_max_left _ _))
  · exact (hnorm.trans (h1 p hp)).trans (le_max_of_le_left (le_max_right _ _))
  · exact (hnorm.trans (h2 p hp)).trans (le_max_of_le_right (le_max_left _ _))
  · exact (hnorm.trans (h3 p hp)).trans (le_max_of_le_right (le_max_right _ _))

/-- For `H` independent of `x`, `Φ(x, p) = ½ H(p)² + D_xH(x, p) · p = ½ H(p)²`. -/
theorem hjPhi_pdep (hHs : Differentiable ℝ Hs) (x p : Eucl n) :
    hjPhi (fun (_ : Eucl n) (q : Eucl n) => Hs q) x p = 1 / 2 * Hs p ^ 2 := by
  have h : HasFDerivAt (hamF (fun (_ : Eucl n) (q : Eucl n) => Hs q))
      ((fderiv ℝ Hs p).comp (ContinuousLinearMap.snd ℝ (Eucl n) (Eucl n))) (x, p) :=
    (hHs p).hasFDerivAt.comp (x, p) (hasFDerivAt_snd (𝕜 := ℝ))
  simp [hjPhi, h.fderiv]

/-- The coercivity `IsCoercivePhi` of an `x`-independent Hamiltonian is `|Hs(p)| → ∞` as
`|p| → ∞`. -/
theorem isCoercivePhi_pdep (hHs : Differentiable ℝ Hs)
    (hcoer : ∀ N : ℝ, ∃ R : ℝ, ∀ p : Eucl n, R ≤ ‖p‖ → N ≤ |Hs p|) :
    IsCoercivePhi (fun (_ : Eucl n) (p : Eucl n) => Hs p) := by
  intro N
  obtain ⟨R, hR⟩ := hcoer (2 * |N| + 1)
  refine ⟨max R 0, le_max_right _ _, fun x p hp => ?_⟩
  rw [hjPhi_pdep hHs]
  have hp' := hR p ((le_max_left _ _).trans hp)
  have h1 : (2 * |N| + 1) ^ 2 ≤ Hs p ^ 2 := by
    rw [← sq_abs (Hs p)]
    exact pow_le_pow_left₀ (by positivity) hp' 2
  have h2 : N ≤ |N| := le_abs_self N
  nlinarith [abs_nonneg N]

/-- The two ways to write the Hamiltonian of a differential: `H` of the covector `D f (x)` through
`rieszSymm` is `H` of the gradient vector. -/
theorem covector_hamiltonian_apply (f : Eucl n → ℝ) (x : Eucl n) :
    Hs (rieszSymm n (fderiv ℝ f x)) = Hs (gradient f x) := rfl

/-- Locally uniform convergence in `(t, x)` order gives locally uniform convergence in `(x, t)`
order, on the swapped set. -/
theorem tendstoLocallyUniformlyOn_swap {ι : Type*} {p : Filter ι} {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [UniformSpace γ] {F : ι → α × β → γ}
    {f : α × β → γ} {s : Set (α × β)} (h : TendstoLocallyUniformlyOn F f p s) :
    TendstoLocallyUniformlyOn (fun i q => F i (q.2, q.1)) (fun q => f (q.2, q.1)) p
      (Prod.swap ⁻¹' s) :=
  h.comp Prod.swap (fun _ hz => hz) continuous_swap.continuousOn

end Conversions

section Main

variable {n : ℕ} {Hs : Eucl n → ℝ}

/-- **Theorem 1.13 of Tran's book with nothing assumed on the viscous solutions, for any
admissible sequence of viscosities.**  Source: `chapter1-HJ.tex` lines 659 to 700, with the
solutions and the bound of the book's hypotheses supplied by Theorem 1.25
(`tran_theorem_1_25`, existence and Bernstein's bound).

Let `Hs ∈ C³(ℝⁿ)` with `|Hs(p)| → ∞` as `|p| → ∞`, `u₀ ∈ C²` with `u₀`, `Du₀`, `D²u₀` bounded,
`n ≥ 1`, and `ε_k > 0` with `ε_k n < 1` and `ε_k → 0`.  There is `C` and, for each `k`, a
global classical solution `U_k` of `u_t + Hs(Du) = ε_k Δu` on `ℝⁿ × [0, ∞)`, `U_k(·, 0) = u₀`
(unique in the class of bounded solutions with bounded gradient on every `[0, T]`), with
`|∂_t U_k| + |D U_k| ≤ C` for `t > 0`, and a strictly increasing `σ` and a continuous `u` on
`[0, ∞) × ℝⁿ` such that `U_{σ j} → u` locally uniformly on `[0, ∞) × ℝⁿ` (the solutions are
functions of `(x, t)`, `u` of `(t, x)`: `U_{σ j}(x, t) → u(t, x)`), `u(0, ·) = u₀` and `u` is a
viscosity solution of `u_t + Hs(Du) = 0` on `(0, ∞) × ℝⁿ`, where `Hs` is evaluated at the vector
`rieszSymm n (Du)` that represents the differential `Du`; also `ε_{σ j} → 0`. -/
theorem vanishing_viscosity_cauchy (hn : 0 < n) (hHs : ContDiff ℝ 3 Hs)
    (hcoer : ∀ N : ℝ, ∃ R : ℝ, ∀ p : Eucl n, R ≤ ‖p‖ → N ≤ |Hs p|)
    {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ} (hu₀ : InitialDatum u₀ A0 A1 A2)
    {E : ℕ → ℝ} (hE : ∀ k, 0 < E k ∧ E k * n < 1) (hE0 : Tendsto E atTop (𝓝 0)) :
    ∃ (C : ℝ) (U : ℕ → Eucl n × ℝ → ℝ),
      (∀ k, IsGlobalHJSolution (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) u₀ (U k) ∧
        (∀ T : ℝ, 0 < T →
          IsViscousHJSolutionL (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) T (U k)) ∧
        (∀ v : Eucl n × ℝ → ℝ, (∀ T : ℝ, 0 < T →
            IsViscousHJSolutionL (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) T v) →
          (∀ x, v (x, 0) = u₀ x) → ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → v (x, t) = U k (x, t)) ∧
        ∀ x : Eucl n, ∀ t : ℝ, 0 < t →
          |deriv (fun s => U k (x, s)) t| + ‖gradient (fun y => U k (y, t)) x‖ ≤ C) ∧
      ∃ (σ : ℕ → ℕ) (u : ℝ × Eucl n → ℝ), StrictMono σ ∧
        Tendsto (fun j => E (σ j)) atTop (𝓝 0) ∧
        ContinuousOn u (Ici 0 ×ˢ univ) ∧
        TendstoLocallyUniformlyOn (fun j (z : ℝ × Eucl n) => U (σ j) (z.2, z.1)) u atTop
          (Ici 0 ×ˢ univ) ∧
        (∀ x : Eucl n, u (0, x) = u₀ x) ∧
        IsViscositySolution (Ioi 0) (fun _ _ p => Hs (rieszSymm n p)) u := by
  set H : Eucl n → Eucl n → ℝ := fun _ p => Hs p with hHdef
  have hH3 : IsBoundedHamiltonian 3 H := isBoundedHamiltonian_pdep hHs
  have hΦ : IsCoercivePhi H := isCoercivePhi_pdep (hHs.differentiable (by norm_num)) hcoer
  obtain ⟨C, hCnn, hC⟩ := tran_theorem_1_25 hn hH3 hΦ hu₀
  choose U hU using fun k => hC (E k) (hE k).1 (hE k).2
  refine ⟨C, U, fun k => ?_, ?_⟩
  · obtain ⟨hglob, hL, -, huniq, hbd⟩ := hU k
    exact ⟨hglob, hL, huniq, hbd⟩
  -- the hypotheses of `exists_vanishing_viscosity_limit`
  have hHc : Continuous (fun ℓ : Eucl n →L[ℝ] ℝ => Hs (rieszSymm n ℓ)) :=
    hHs.continuous.comp (rieszSymm n).continuous
  have hcl : ∀ k, ∀ T : ℝ, 0 < T → ∃ A0' A1' A2' : ℝ,
      IsClosedHJSolution (E k) 0 H T (U k) A0' A1' A2' := fun k => (hU k).1.closed
  obtain ⟨σ, u, hσ, hcont, hconv, hinit, hvisc⟩ := exists_vanishing_viscosity_limit hHc
    (u₀ := u₀) hCnn (ε := E) (fun k => (hE k).1) hE0 (uk := fun k z => U k (z.2, z.1))
    (fun k z hz => by
      have h0 : 0 ≤ z.1 := hz.1
      obtain ⟨A0', A1', A2', hA⟩ := hcl k (z.1 + 1) (by linarith)
      have hc : ContinuousOn (fun w : ℝ × Eucl n => U k (w.2, w.1))
          (Icc 0 (z.1 + 1) ×ˢ (univ : Set (Eucl n))) :=
        hA.heat.cont.comp continuous_swap.continuousOn (fun w hw => ⟨trivial, hw.1⟩)
      have hmem : Icc 0 (z.1 + 1) ×ˢ (univ : Set (Eucl n)) ∈ 𝓝[Ici 0 ×ˢ univ] z := by
        rw [mem_nhdsWithin]
        exact ⟨Iio (z.1 + 1) ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨lt_add_one z.1, trivial⟩,
          fun w hw => ⟨⟨hw.2.1, hw.1.1.le⟩, trivial⟩⟩
      exact (hc z ⟨⟨h0, by linarith⟩, trivial⟩).mono_of_mem_nhdsWithin hmem)
    (fun k t ht x => by
      have h0 : 0 < t := ht
      obtain ⟨A0', A1', A2', hA⟩ := hcl k (t + 1) (by linarith)
      have h1 := (hA.heat.t_smooth x).contDiffAt (Ioc_mem_nhds h0 (lt_add_one t))
      exact h1.differentiableAt one_ne_zero)
    (fun k t ht x => by
      have h0 : 0 < t := ht
      obtain ⟨A0', A1', A2', hA⟩ := hcl k (t + 1) (by linarith)
      exact (hA.smooth t ⟨h0.le, by linarith⟩).contDiffAt)
    (fun k t ht x => by
      have h0 : 0 < t := ht
      obtain ⟨A0', A1', A2', hA⟩ := hcl k (t + 1) (by linarith)
      have h := hA.eq (x, t) ⟨trivial, h0, lt_add_one t⟩
      rw [PDEBase.laplacian_eq_sum_fderiv_euclidean]
      show deriv (fun s => U k (x, s)) t + Hs (rieszSymm n (fderiv ℝ (fun y => U k (y, t)) x)) =
        E k * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => U k (y, t))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      rw [covector_hamiltonian_apply (Hs := Hs)]
      simp only [zero_mul, add_zero, hHdef] at h
      linarith)
    (fun k x => (hU k).1.init x)
    (fun k t ht x => by
      have h0 : 0 < t := ht
      have h := (hU k).2.2.2.2 x t h0
      have e : ‖fderiv ℝ (fun y => U k (y, t)) x‖ = ‖gradient (fun y => U k (y, t)) x‖ :=
        norm_dx1_eq_gradient (U k) x t
      show |deriv (fun s => U k (x, s)) t| + ‖fderiv ℝ (fun y => U k (y, t)) x‖ ≤ C
      rw [e]
      exact h)
  exact ⟨σ, u, hσ, hE0.comp hσ.tendsto_atTop, hcont, hconv, hinit, hvisc⟩

/-- **Theorem 1.13 of Tran's book with nothing assumed on the viscous solutions** (`H = H(p)`),
for the viscosities `ε_k = 1 / (n (k + 2))`.  This is `vanishing_viscosity_cauchy` with that
sequence (`ε_k n < 1`, `ε_k → 0`); see there and in the module docstring for the statement and the
differences from the book. -/
theorem tran_theorem_1_13_unconditional (hn : 0 < n) (hHs : ContDiff ℝ 3 Hs)
    (hcoer : ∀ N : ℝ, ∃ R : ℝ, ∀ p : Eucl n, R ≤ ‖p‖ → N ≤ |Hs p|)
    {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ} (hu₀ : InitialDatum u₀ A0 A1 A2) :
    ∃ E : ℕ → ℝ, (∀ k, 0 < E k ∧ E k * n < 1) ∧ Tendsto E atTop (𝓝 0) ∧
    ∃ (C : ℝ) (U : ℕ → Eucl n × ℝ → ℝ),
      (∀ k, IsGlobalHJSolution (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) u₀ (U k) ∧
        (∀ T : ℝ, 0 < T →
          IsViscousHJSolutionL (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) T (U k)) ∧
        (∀ v : Eucl n × ℝ → ℝ, (∀ T : ℝ, 0 < T →
            IsViscousHJSolutionL (E k) 0 (fun (_ : Eucl n) (p : Eucl n) => Hs p) T v) →
          (∀ x, v (x, 0) = u₀ x) → ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → v (x, t) = U k (x, t)) ∧
        ∀ x : Eucl n, ∀ t : ℝ, 0 < t →
          |deriv (fun s => U k (x, s)) t| + ‖gradient (fun y => U k (y, t)) x‖ ≤ C) ∧
      ∃ (σ : ℕ → ℕ) (u : ℝ × Eucl n → ℝ), StrictMono σ ∧
        Tendsto (fun j => E (σ j)) atTop (𝓝 0) ∧
        ContinuousOn u (Ici 0 ×ˢ univ) ∧
        TendstoLocallyUniformlyOn (fun j (z : ℝ × Eucl n) => U (σ j) (z.2, z.1)) u atTop
          (Ici 0 ×ˢ univ) ∧
        (∀ x : Eucl n, u (0, x) = u₀ x) ∧
        IsViscositySolution (Ioi 0) (fun _ _ p => Hs (rieszSymm n p)) u := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : ∀ k : ℕ, 0 < 1 / ((n : ℝ) * ((k : ℝ) + 2)) ∧
      1 / ((n : ℝ) * ((k : ℝ) + 2)) * n < 1 := fun k => by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    refine ⟨by positivity, ?_⟩
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    nlinarith
  have hE0 : Tendsto (fun k : ℕ => 1 / ((n : ℝ) * ((k : ℝ) + 2))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.const_mul_atTop hn'
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  exact ⟨fun k => 1 / ((n : ℝ) * ((k : ℝ) + 2)), hE, hE0,
    vanishing_viscosity_cauchy hn hHs hcoer hu₀ hE hE0⟩

end Main

end PDEBase.HamiltonJacobi

end
