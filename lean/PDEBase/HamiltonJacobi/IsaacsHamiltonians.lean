/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.IsaacsHamiltonians

/-!
# Isaacs Lower and Upper Hamiltonians and Max–Min Representation

This file formalizes two results from Chapter 3 (`chapter3-HJ.tex`) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*:

* `lowerIsaacsHamiltonian`, `upperIsaacsHamiltonian`: the lower and upper Hamiltonians of a
  two-player zero-sum differential game (`chapter3-HJ.tex`, lines 145–151).
* `lowerIsaacsHamiltonian_attained`, `upperIsaacsHamiltonian_attained`: attainment of all inner
  and outer extrema when `A` and `B` are compact and nonempty and `f, h` are continuous.
* `isaacsHamiltonians_lipschitz_and_le`: **Lemma 3.3** (`chapter3-HJ.tex`, lines 153–166),
  proving uniform Lipschitz bounds in `p` and `x` and the ordering `H⁻ ≤ H⁺`.
* `isaacsHamiltonians_dual_lipschitz`: corollary of Lemma 3.3 in the dual-functional form
  `H₀ p x` expected by `PDEBase.HamiltonJacobi.viscosity_comparison`.
* `lipschitz_hamiltonian_eq_max_min`: **Lemma 3.10** (`chapter3-HJ.tex`, lines 548–567),
  representing a `C`-Lipschitz Hamiltonian on `closedBall 0 R` as the max–min of affine functions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Metric Topology Filter
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Definitions of the lower and upper Isaacs Hamiltonians

`lowerIsaacsHamiltonian` and `upperIsaacsHamiltonian` are in
`PDEBase.Spec.HamiltonJacobi.IsaacsHamiltonians`. -/

/-! ### Continuity and attainment of extrema on compact spaces -/

private lemma continuous_ciInf_of_compact {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    {g : A → B → ℝ} (hg : Continuous (Function.uncurry g)) :
    Continuous (fun a => ⨅ b : B, g a b) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  -- For each b ∈ B, find a neighborhood U_b × V_b of (a₀, b) where |g a b' - g a₀ b'| < ε / 2
  have hloc : ∀ b : B, ∃ U ∈ 𝓝 a₀, ∃ V ∈ 𝓝 b,
      ∀ a ∈ U, ∀ b' ∈ V, |g a b' - g a₀ b'| < ε / 2 := by
    intro b
    have hc : ContinuousAt (Function.uncurry g) (a₀, b) := hg.continuousAt
    rw [ContinuousAt, Metric.tendsto_nhds] at hc
    obtain ⟨W, hW, hW_ball⟩ := Filter.eventually_iff_exists_mem.mp
      (hc (ε / 4) (by linarith))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
    obtain ⟨U, hU, V, hV, hUV⟩ := hW
    refine ⟨U, hU, V, hV, fun a ha b' hb' => ?_⟩
    have h1 := hW_ball (a, b') (hUV ⟨ha, hb'⟩)
    have h2 := hW_ball (a₀, b') (hUV ⟨mem_of_mem_nhds hU, hb'⟩)
    simp only [Function.uncurry_apply_pair, Real.dist_eq] at h1 h2
    have htri : g a b' - g a₀ b' = (g a b' - g a₀ b) - (g a₀ b' - g a₀ b) := by ring
    rw [htri]
    calc |(g a b' - g a₀ b) - (g a₀ b' - g a₀ b)|
        ≤ |g a b' - g a₀ b| + |g a₀ b' - g a₀ b| := abs_sub _ _
      _ < ε / 4 + ε / 4 := add_lt_add h1 h2
      _ = ε / 2 := by ring
  choose U hU V hV hUV using hloc
  have hcov : (Set.univ : Set B) ⊆ ⋃ b : B, interior (V b) := fun b _ =>
    Set.mem_iUnion.mpr ⟨b, mem_interior_iff_mem_nhds.mpr (hV b)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun b => interior (V b))
    (fun _ => isOpen_interior) hcov
  have hU_mem : (⋂ b ∈ s, U b) ∈ 𝓝 a₀ := (Filter.biInter_finset_mem s).mpr fun b _ => hU b
  filter_upwards [hU_mem] with a ha
  have hdiff : ∀ b : B, |g a b - g a₀ b| < ε / 2 := by
    intro b
    obtain ⟨b₀, hb₀s, hbV⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ b))
    exact hUV b₀ a (Set.mem_iInter₂.mp ha b₀ hb₀s) b (interior_subset hbV)
  have hbdd_a : BddBelow (range (g a)) :=
    (isCompact_range (hg.comp (continuous_const.prodMk continuous_id))).bddBelow
  have hbdd_a0 : BddBelow (range (g a₀)) :=
    (isCompact_range (hg.comp (continuous_const.prodMk continuous_id))).bddBelow
  -- Direct two-sided bound on ciInf
  have hup : (⨅ b : B, g a b) - (⨅ b : B, g a₀ b) ≤ ε / 2 := by
    have hle : (⨅ b : B, g a b) - ε / 2 ≤ ⨅ b : B, g a₀ b := le_ciInf fun b => by
      have h1 : (⨅ b' : B, g a b') ≤ g a b := ciInf_le hbdd_a b
      have h2 : g a b - g a₀ b ≤ ε / 2 := (le_abs_self _).trans (hdiff b).le
      linarith
    linarith
  have hlo : (⨅ b : B, g a₀ b) - (⨅ b : B, g a b) ≤ ε / 2 := by
    have hle : (⨅ b : B, g a₀ b) - ε / 2 ≤ ⨅ b : B, g a b := le_ciInf fun b => by
      have h1 : (⨅ b' : B, g a₀ b') ≤ g a₀ b := ciInf_le hbdd_a0 b
      have h2 : g a₀ b - g a b ≤ ε / 2 := by
        have := (abs_sub_comm (g a b) (g a₀ b) ▸ hdiff b).le
        exact (le_abs_self _).trans this
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma continuous_ciSup_of_compact {A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [Nonempty A] [TopologicalSpace B]
    {g : A → B → ℝ} (hg : Continuous (Function.uncurry g)) :
    Continuous (fun b => ⨆ a : A, g a b) := by
  have hg' : Continuous (Function.uncurry (fun b a => -g a b)) :=
    (hg.comp continuous_swap).neg
  have hcont := (continuous_ciInf_of_compact hg').neg
  have heq : (fun b => -(⨅ a : A, -g a b)) = fun b => ⨆ a : A, g a b := by
    ext b
    have hgb : Continuous (fun a => g a b) := hg.comp (continuous_id.prodMk continuous_const)
    have hbdd_sup : BddAbove (range fun a : A => g a b) := (isCompact_range hgb).bddAbove
    have hbdd_inf : BddBelow (range fun a : A => -g a b) := (isCompact_range hgb.neg).bddBelow
    apply le_antisymm
    · rw [neg_le]
      refine le_ciInf fun a => ?_
      exact neg_le_neg (le_ciSup hbdd_sup a)
    · refine ciSup_le fun a => ?_
      exact le_neg.mp (ciInf_le hbdd_inf a)
  exact heq ▸ hcont

/-- **Attainment of extrema in `lowerIsaacsHamiltonian`** (`chapter3-HJ.tex`, line 148):
When `A` and `B` are compact and nonempty and `f, h` are continuous, both the inner minimum over
`B` and the outer maximum over `A` are attained. -/
theorem lowerIsaacsHamiltonian_attained
    {n : ℕ} {A B : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × A × B => f q.1 q.2.1 q.2.2))
    (hh_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × A × B => h q.1 q.2.1 q.2.2))
    (x p : EuclideanSpace ℝ (Fin n)) :
    (∀ a : A, ∃ b : B,
      (∀ b' : B, inner ℝ (f x a b) p + h x a b ≤ inner ℝ (f x a b') p + h x a b') ∧
      (⨅ b' : B, (inner ℝ (f x a b') p + h x a b')) = inner ℝ (f x a b) p + h x a b) ∧
    (∃ a : A,
      (∀ a' : A, (⨅ b : B, (inner ℝ (f x a' b) p + h x a' b)) ≤
        ⨅ b : B, (inner ℝ (f x a b) p + h x a b)) ∧
      lowerIsaacsHamiltonian f h x p = ⨅ b : B, (inner ℝ (f x a b) p + h x a b)) := by
  let g : A → B → ℝ := fun a b => inner ℝ (f x a b) p + h x a b
  have hg_cont : Continuous (Function.uncurry g) := by
    have h1 : Continuous (fun q : A × B => f x q.1 q.2) :=
      hf_cont.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun q : A × B => h x q.1 q.2) :=
      hh_cont.comp (continuous_const.prodMk continuous_id)
    exact (h1.inner continuous_const).add h2
  constructor
  · intro a
    have hga : Continuous (g a) := hg_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨b, _, hb_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hga.continuousOn
    refine ⟨b, fun b' => hb_min (Set.mem_univ b'), ?_⟩
    apply le_antisymm
    · exact ciInf_le (isCompact_range hga).bddBelow b
    · exact le_ciInf fun b' => hb_min (Set.mem_univ b')
  · have hinf_cont : Continuous (fun a : A => ⨅ b : B, g a b) :=
      continuous_ciInf_of_compact hg_cont
    obtain ⟨a, _, ha_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hinf_cont.continuousOn
    refine ⟨a, fun a' => ha_max (Set.mem_univ a'), ?_⟩
    apply le_antisymm
    · exact ciSup_le fun a' => ha_max (Set.mem_univ a')
    · exact le_ciSup (isCompact_range hinf_cont).bddAbove a

/-- **Attainment of extrema in `upperIsaacsHamiltonian`** (`chapter3-HJ.tex`, line 149):
When `A` and `B` are compact and nonempty and `f, h` are continuous, both the inner maximum over
`A` and the outer minimum over `B` are attained. -/
theorem upperIsaacsHamiltonian_attained
    {n : ℕ} {A B : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × A × B => f q.1 q.2.1 q.2.2))
    (hh_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × A × B => h q.1 q.2.1 q.2.2))
    (x p : EuclideanSpace ℝ (Fin n)) :
    (∀ b : B, ∃ a : A,
      (∀ a' : A, inner ℝ (f x a' b) p + h x a' b ≤ inner ℝ (f x a b) p + h x a b) ∧
      (⨆ a' : A, (inner ℝ (f x a' b) p + h x a' b)) = inner ℝ (f x a b) p + h x a b) ∧
    (∃ b : B,
      (∀ b' : B, (⨆ a : A, (inner ℝ (f x a b) p + h x a b)) ≤
        ⨆ a : A, (inner ℝ (f x a b') p + h x a b')) ∧
      upperIsaacsHamiltonian f h x p = ⨆ a : A, (inner ℝ (f x a b) p + h x a b)) := by
  let g : A → B → ℝ := fun a b => inner ℝ (f x a b) p + h x a b
  have hg_cont : Continuous (Function.uncurry g) := by
    have h1 : Continuous (fun q : A × B => f x q.1 q.2) :=
      hf_cont.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun q : A × B => h x q.1 q.2) :=
      hh_cont.comp (continuous_const.prodMk continuous_id)
    exact (h1.inner continuous_const).add h2
  constructor
  · intro b
    have hgb : Continuous (fun a => g a b) := hg_cont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨a, _, ha_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hgb.continuousOn
    refine ⟨a, fun a' => ha_max (Set.mem_univ a'), ?_⟩
    apply le_antisymm
    · exact ciSup_le fun a' => ha_max (Set.mem_univ a')
    · exact le_ciSup (isCompact_range hgb).bddAbove a
  · have hsup_cont : Continuous (fun b : B => ⨆ a : A, g a b) :=
      continuous_ciSup_of_compact hg_cont
    obtain ⟨b, _, hb_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hsup_cont.continuousOn
    refine ⟨b, fun b' => hb_min (Set.mem_univ b'), ?_⟩
    apply le_antisymm
    · exact ciInf_le (isCompact_range hsup_cont).bddBelow b
    · exact le_ciInf fun b' => hb_min (Set.mem_univ b')

/-! ### Lemma 3.3: Lipschitz bounds and ordering of `H⁻` and `H⁺` -/

private lemma abs_ciInf_sub_ciInf_le {ι : Type*} [Nonempty ι] {u v : ι → ℝ} {M : ℝ}
    (hu : BddBelow (range u)) (hv : BddBelow (range v)) (hdiff : ∀ i, |u i - v i| ≤ M) :
    |(⨅ i, u i) - (⨅ i, v i)| ≤ M := by
  rw [abs_le]
  constructor
  · have h : (⨅ i, v i) ≤ (⨅ i, u i) + M := by
      have : (⨅ i, v i) - M ≤ (⨅ i, u i) := le_ciInf fun i => by
        have h1 := ciInf_le hv i
        have h2 := (abs_le.mp (hdiff i)).1
        linarith
      linarith
    linarith
  · have h : (⨅ i, u i) - M ≤ (⨅ i, v i) := le_ciInf fun i => by
      have h1 := ciInf_le hu i
      have h2 := (abs_le.mp (hdiff i)).2
      linarith
    linarith

private lemma abs_ciSup_sub_ciSup_le {ι : Type*} [Nonempty ι] {u v : ι → ℝ} {M : ℝ}
    (hu : BddAbove (range u)) (hv : BddAbove (range v)) (hdiff : ∀ i, |u i - v i| ≤ M) :
    |(⨆ i, u i) - (⨆ i, v i)| ≤ M := by
  rw [abs_le]
  constructor
  · have h : (⨆ i, v i) ≤ (⨆ i, u i) + M := ciSup_le fun i => by
      have h1 := le_ciSup hu i
      have h2 := (abs_le.mp (hdiff i)).1
      linarith
    linarith
  · have h : (⨆ i, u i) ≤ (⨆ i, v i) + M := ciSup_le fun i => by
      have h1 := le_ciSup hv i
      have h2 := (abs_le.mp (hdiff i)).2
      linarith
    linarith

/-- **Lemma 3.3** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, lines 153–166):

Let `A` and `B` be compact nonempty spaces, and let `f : ℝ^n × A × B → ℝ^n` and
`h : ℝ^n × A × B → ℝ` be continuous, bounded by `C ≥ 0`, and `C`-Lipschitz in `x` uniformly in
`(a, b)`. Then:
1. Both `H⁻` and `H⁺` satisfy `|H^±(x, p) - H^±(x, q)| ≤ C ‖p - q‖` and
   `|H^±(x, p) - H^±(y, p)| ≤ C (1 + ‖p‖) ‖x - y‖`.
2. `H⁻(x, p) ≤ H⁺(x, p)` for all `x, p`. -/
theorem isaacsHamiltonians_lipschitz_and_le
    {n : ℕ} {A B : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    {C : ℝ} (hC : 0 ≤ C)
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × A × B => f q.1 q.2.1 q.2.2))
    (hf_bdd : ∀ x a b, ‖f x a b‖ ≤ C)
    (hf_lip : ∀ x y a b, ‖f x a b - f y a b‖ ≤ C * ‖x - y‖)
    (hh_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × A × B => h q.1 q.2.1 q.2.2))
    (_hh_bdd : ∀ x a b, |h x a b| ≤ C)
    (hh_lip : ∀ x y a b, |h x a b - h y a b| ≤ C * ‖x - y‖) :
    (∀ x p q, |lowerIsaacsHamiltonian f h x p - lowerIsaacsHamiltonian f h x q| ≤ C * ‖p - q‖) ∧
    (∀ x y p, |lowerIsaacsHamiltonian f h x p - lowerIsaacsHamiltonian f h y p| ≤
      C * (1 + ‖p‖) * ‖x - y‖) ∧
    (∀ x p q, |upperIsaacsHamiltonian f h x p - upperIsaacsHamiltonian f h x q| ≤ C * ‖p - q‖) ∧
    (∀ x y p, |upperIsaacsHamiltonian f h x p - upperIsaacsHamiltonian f h y p| ≤
      C * (1 + ‖p‖) * ‖x - y‖) ∧
    (∀ x p, lowerIsaacsHamiltonian f h x p ≤ upperIsaacsHamiltonian f h x p) := by
  have _ := hC
  have hg_cont : ∀ x p : EuclideanSpace ℝ (Fin n),
      Continuous (Function.uncurry fun a b => inner ℝ (f x a b) p + h x a b) := fun x p =>
    ((hf_cont.comp (continuous_const.prodMk continuous_id)).inner continuous_const).add
      (hh_cont.comp (continuous_const.prodMk continuous_id))
  have hbdd_inf : ∀ x p a,
      BddBelow (range fun b : B => inner ℝ (f x a b) p + h x a b) := fun x p a =>
    (isCompact_range ((hg_cont x p).comp (continuous_const.prodMk continuous_id))).bddBelow
  have hbdd_sup : ∀ x p b,
      BddAbove (range fun a : A => inner ℝ (f x a b) p + h x a b) := fun x p b =>
    (isCompact_range ((hg_cont x p).comp (continuous_id.prodMk continuous_const))).bddAbove
  have hbdd_outer_sup : ∀ x p,
      BddAbove (range fun a : A => ⨅ b : B, (inner ℝ (f x a b) p + h x a b)) := fun x p =>
    (isCompact_range (continuous_ciInf_of_compact (hg_cont x p))).bddAbove
  have hbdd_outer_inf : ∀ x p,
      BddBelow (range fun b : B => ⨆ a : A, (inner ℝ (f x a b) p + h x a b)) := fun x p =>
    (isCompact_range (continuous_ciSup_of_compact (hg_cont x p))).bddBelow
  have hdiff_p : ∀ x p q a b,
      |(inner ℝ (f x a b) p + h x a b) - (inner ℝ (f x a b) q + h x a b)| ≤ C * ‖p - q‖ := by
    intro x p q a b
    have hsub : (inner ℝ (f x a b) p + h x a b) - (inner ℝ (f x a b) q + h x a b) =
        inner ℝ (f x a b) (p - q) := by
      rw [inner_sub_right]; ring
    rw [hsub]
    calc |inner ℝ (f x a b) (p - q)| ≤ ‖f x a b‖ * ‖p - q‖ := abs_real_inner_le_norm _ _
      _ ≤ C * ‖p - q‖ := mul_le_mul_of_nonneg_right (hf_bdd x a b) (norm_nonneg _)
  have hdiff_x : ∀ x y p a b,
      |(inner ℝ (f x a b) p + h x a b) - (inner ℝ (f y a b) p + h y a b)| ≤
        C * (1 + ‖p‖) * ‖x - y‖ := by
    intro x y p a b
    have hsub : (inner ℝ (f x a b) p + h x a b) - (inner ℝ (f y a b) p + h y a b) =
        inner ℝ (f x a b - f y a b) p + (h x a b - h y a b) := by
      rw [inner_sub_left]; ring
    rw [hsub]
    calc |inner ℝ (f x a b - f y a b) p + (h x a b - h y a b)|
        ≤ |inner ℝ (f x a b - f y a b) p| + |h x a b - h y a b| := abs_add_le _ _
      _ ≤ ‖f x a b - f y a b‖ * ‖p‖ + C * ‖x - y‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (hh_lip x y a b)
      _ ≤ (C * ‖x - y‖) * ‖p‖ + C * ‖x - y‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hf_lip x y a b) (norm_nonneg p)) le_rfl
      _ = C * (1 + ‖p‖) * ‖x - y‖ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x p q
    exact abs_ciSup_sub_ciSup_le (hbdd_outer_sup x p) (hbdd_outer_sup x q) fun a =>
      abs_ciInf_sub_ciInf_le (hbdd_inf x p a) (hbdd_inf x q a) fun b => hdiff_p x p q a b
  · intro x y p
    exact abs_ciSup_sub_ciSup_le (hbdd_outer_sup x p) (hbdd_outer_sup y p) fun a =>
      abs_ciInf_sub_ciInf_le (hbdd_inf x p a) (hbdd_inf y p a) fun b => hdiff_x x y p a b
  · intro x p q
    exact abs_ciInf_sub_ciInf_le (hbdd_outer_inf x p) (hbdd_outer_inf x q) fun b =>
      abs_ciSup_sub_ciSup_le (hbdd_sup x p b) (hbdd_sup x q b) fun a => hdiff_p x p q a b
  · intro x y p
    exact abs_ciInf_sub_ciInf_le (hbdd_outer_inf x p) (hbdd_outer_inf y p) fun b =>
      abs_ciSup_sub_ciSup_le (hbdd_sup x p b) (hbdd_sup y p b) fun a => hdiff_x x y p a b
  · -- Part (ii): H⁻ ≤ H⁺ (following Tran lines 171–180)
    intro x p
    refine ciSup_le fun a => ?_
    refine le_ciInf fun b => ?_
    exact (ciInf_le (hbdd_inf x p a) b).trans (le_ciSup (hbdd_sup x p b) a)

/-- **Corollary of Lemma 3.3 in dual-functional form** (matching `viscosity_comparison` in
`PDEBase.HamiltonJacobi.ViscosityUniqueness`): both `H⁻` and `H⁺`, viewed as functions of
`(p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)` and `x` via `InnerProductSpace.toDual`, satisfy the two
Lipschitz conditions of `viscosity_comparison`. -/
theorem isaacsHamiltonians_dual_lipschitz
    {n : ℕ} {A B : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    {C : ℝ} (hC : 0 ≤ C)
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × A × B => f q.1 q.2.1 q.2.2))
    (hf_bdd : ∀ x a b, ‖f x a b‖ ≤ C)
    (hf_lip : ∀ x y a b, ‖f x a b - f y a b‖ ≤ C * ‖x - y‖)
    (hh_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × A × B => h q.1 q.2.1 q.2.2))
    (hh_bdd : ∀ x a b, |h x a b| ≤ C)
    (hh_lip : ∀ x y a b, |h x a b - h y a b| ≤ C * ‖x - y‖) :
    let toVec := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    let Hminus : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p x => lowerIsaacsHamiltonian f h x (toVec p)
    let Hplus : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p x => upperIsaacsHamiltonian f h x (toVec p)
    (∀ p q x, |Hminus p x - Hminus q x| ≤ C * ‖p - q‖) ∧
    (∀ p x y, |Hminus p x - Hminus p y| ≤ C * ‖x - y‖ * (1 + ‖p‖)) ∧
    (∀ p q x, |Hplus p x - Hplus q x| ≤ C * ‖p - q‖) ∧
    (∀ p x y, |Hplus p x - Hplus p y| ≤ C * ‖x - y‖ * (1 + ‖p‖)) := by
  obtain ⟨hmp, hmx, hpp, hpx, _⟩ :=
    isaacsHamiltonians_lipschitz_and_le hC hf_cont hf_bdd hf_lip hh_cont hh_bdd hh_lip
  let toVec := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have hnorm : ∀ p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ‖toVec p‖ = ‖p‖ :=
    fun p => LinearIsometryEquiv.norm_map toVec p
  have hnorm_sub : ∀ p q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ‖toVec p - toVec q‖ = ‖p - q‖ := by
    intro p q; rw [← map_sub]; exact hnorm (p - q)
  refine ⟨fun p q x => ?_, fun p x y => ?_, fun p q x => ?_, fun p x y => ?_⟩
  · simpa [hnorm_sub] using hmp x (toVec p) (toVec q)
  · simpa [hnorm, mul_comm, mul_left_comm, mul_assoc] using hmx x y (toVec p)
  · simpa [hnorm_sub] using hpp x (toVec p) (toVec q)
  · simpa [hnorm, mul_comm, mul_left_comm, mul_assoc] using hpx x y (toVec p)

/-! ### Lemma 3.10: Lipschitz Hamiltonian as a max–min of affine functions -/

private lemma neg_norm_eq_ciInf_inner_unitBall {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    -‖q‖ = ⨅ b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, inner ℝ q b.1 := by
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  have hbdd : BddBelow (range fun b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      inner ℝ q b.1) := by
    refine ⟨-‖q‖, ?_⟩
    rintro _ ⟨b, rfl⟩
    have hb : ‖b.1‖ ≤ 1 := mem_closedBall_zero_iff.mp b.2
    have hcs := abs_real_inner_le_norm q b.1
    have hmul : ‖q‖ * ‖b.1‖ ≤ ‖q‖ := by nlinarith [norm_nonneg q]
    linarith [(abs_le.mp hcs).1]
  apply le_antisymm
  · refine le_ciInf fun b => ?_
    have hb : ‖b.1‖ ≤ 1 := mem_closedBall_zero_iff.mp b.2
    have hcs := abs_real_inner_le_norm q b.1
    have hmul : ‖q‖ * ‖b.1‖ ≤ ‖q‖ := by nlinarith [norm_nonneg q]
    linarith [(abs_le.mp hcs).1]
  · by_cases hq : q = 0
    · subst hq
      have h0 := ciInf_le hbdd ⟨0, mem_closedBall_self zero_le_one⟩
      simp at h0 ⊢
    · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      let b₀ : EuclideanSpace ℝ (Fin n) := (-(‖q‖⁻¹)) • q
      have hb₀_mem : b₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        simp only [b₀, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hq_pos),
          inv_mul_cancel₀ hq_pos.ne', le_rfl]
      have hle := ciInf_le hbdd ⟨b₀, hb₀_mem⟩
      have hval : inner ℝ q b₀ = -‖q‖ := by
        simp only [b₀, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hq_pos.ne']
      simpa [hval] using hle

/-- **Lemma 3.10** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, lines 548–567):

Let `H : ℝ^n × ℝ^n → ℝ` be `C`-Lipschitz in `p` (`0 ≤ C`), and fix `R ≥ 0`. Then for every
`x ∈ ℝ^n` and every `p ∈ closedBall 0 R`,
`H(x, p) = sup_{a ∈ closedBall 0 R} inf_{b ∈ closedBall 0 1} (H(x, a) + C ⟪p - a, b⟫_ℝ)`,
where both the inner infimum and the outer supremum are attained.

Note: `chapter3-HJ.tex` line 549 invokes all of (3.20) (`con:H-Lip-terminal formula`), but the proof
at lines 558–567 uses only the `p`-Lipschitz bound stated here. -/
theorem lipschitz_hamiltonian_eq_max_min
    {n : ℕ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hLip : ∀ x p q, |H x p - H x q| ≤ C * ‖p - q‖)
    (x : EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    H x p =
      ⨆ a : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ⨅ b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          (H x a.1 + C * inner ℝ (p - a.1) b.1) := by
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    ⟨⟨0, mem_closedBall_self hR⟩⟩
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  -- Step 2 of Tran's proof: for each a, inf_{|b| ≤ 1} (H x a + C ⟪p - a, b⟫) = H x a - C ‖p - a‖
  have hinner : ∀ a : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      (⨅ b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        (H x a.1 + C * inner ℝ (p - a.1) b.1)) = H x a.1 - C * ‖p - a.1‖ := by
    intro a
    have hbdd_b : BddBelow (range fun b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        H x a.1 + C * inner ℝ (p - a.1) b.1) := by
      refine ⟨H x a.1 - C * ‖p - a.1‖, ?_⟩
      rintro _ ⟨b, rfl⟩
      have hb : ‖b.1‖ ≤ 1 := mem_closedBall_zero_iff.mp b.2
      have hcs := abs_real_inner_le_norm (p - a.1) b.1
      have h1 : -‖p - a.1‖ ≤ inner ℝ (p - a.1) b.1 := by
        have hmul : ‖p - a.1‖ * ‖b.1‖ ≤ ‖p - a.1‖ := by nlinarith [norm_nonneg (p - a.1)]
        linarith [(abs_le.mp hcs).1]
      have h2 := mul_le_mul_of_nonneg_left h1 hC
      linarith
    apply le_antisymm
    · -- Use attainment of the inner infimum directly
      by_cases hpa : p - a.1 = 0
      · have h0 := ciInf_le hbdd_b ⟨0, mem_closedBall_self zero_le_one⟩
        simp [hpa] at h0 ⊢
      · have hpos : 0 < ‖p - a.1‖ := norm_pos_iff.mpr hpa
        let b₀ : EuclideanSpace ℝ (Fin n) := (-(‖p - a.1‖⁻¹)) • (p - a.1)
        have hb₀_mem : b₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          simp only [b₀, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hpos),
            inv_mul_cancel₀ hpos.ne', le_rfl]
        have hle := ciInf_le hbdd_b ⟨b₀, hb₀_mem⟩
        have hval : inner ℝ (p - a.1) b₀ = -‖p - a.1‖ := by
          simp only [b₀, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hpos.ne']
        have hle' : (⨅ b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            (H x a.1 + C * inner ℝ (p - a.1) b.1)) ≤ H x a.1 + C * (-‖p - a.1‖) := by
          simpa [hval] using hle
        linarith
    · refine le_ciInf fun b => ?_
      have hb : ‖b.1‖ ≤ 1 := mem_closedBall_zero_iff.mp b.2
      have hcs := abs_real_inner_le_norm (p - a.1) b.1
      have h1 : -‖p - a.1‖ ≤ inner ℝ (p - a.1) b.1 := by
        have hmul : ‖p - a.1‖ * ‖b.1‖ ≤ ‖p - a.1‖ := by nlinarith [norm_nonneg (p - a.1)]
        linarith [(abs_le.mp hcs).1]
      have h2 := mul_le_mul_of_nonneg_left h1 hC
      linarith
  -- Step 1 of Tran's proof: H x p = max_{a ∈ closedBall 0 R} (H x a - C ‖p - a‖)
  simp_rw [hinner]
  have hbdd_a : BddAbove (range fun a : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R =>
      H x a.1 - C * ‖p - a.1‖) := by
    refine ⟨H x p, ?_⟩
    rintro _ ⟨a, rfl⟩
    have h := (abs_le.mp (hLip x a.1 p)).2
    rw [norm_sub_rev] at h
    linarith
  apply le_antisymm
  · have hle := le_ciSup hbdd_a ⟨p, hp⟩
    simpa using hle
  · refine ciSup_le fun a => ?_
    have h := (abs_le.mp (hLip x a.1 p)).2
    rw [norm_sub_rev] at h
    linarith

end PDEBase.HamiltonJacobi

end
