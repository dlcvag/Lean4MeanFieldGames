/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.ConeConstraints
import AnalysisBase.Convex.Lagrangian

/-!
# Cone-Program Lagrangians, Strong Duality under Slater's Condition, and the Multiplier Theorem

This module completes the formalization of Chapter III, Section 5 of I. Ekeland and R. Témam,
*Convex Analysis and Variational Problems* (SIAM, 1999, pp. 63–68):

1. **Computation of the Lagrangian and saddle-point characterization `(5.28)`–`(5.31)` (p. 67):**
   for the cone-constraint perturbation function
   `Φ(u, p) = if u ∈ A ∧ p - B u ∈ K then (J u : EReal) else ⊤`, its Lagrangian
   `lagrangian Φ u p*` equals `⊤` for `u ∉ A`, `((J u - p* (B u) : ℝ) : EReal)` for `u ∈ A` and
   `-p* ∈ K*`, and `⊥` for `u ∈ A` and `-p* ∉ K*`. When `A` is nonempty, `(u_bar, pstar_bar)` is a
   global saddle point of `lagrangian Φ` if and only if `u_bar ∈ A`, `-pstar_bar ∈ K*`, and
   `(5.30)` holds.
2. **Zero duality gap and dual attainment under Slater's condition without coercivity (p. 66):**
   from stability (`coneValueFunction_proper_convex_supported_of_slater`, Proposition III.5.1),
   there exists a dual multiplier `pstar_bar` with `-pstar_bar ∈ K*` solving `(5.23)` with zero
   duality gap.
3. **Theorem III.5.1 (p. 68):** under convexity, closedness of `K`, Slater's condition `(5.24)`,
   and finite primal infimum, `u_bar ∈ A` solves `(5.14)` if and only if there exists
   `pstar_bar` with `-pstar_bar ∈ K*` satisfying `(5.30)`, and every such multiplier satisfies the
   complementary slackness relation `(5.32)` `pstar_bar (B u_bar) = 0`.

## Main results

* `AnalysisBase.Convex.cone_lagrangian_eq`: closed formula `(5.28)` (p. 67).
* `AnalysisBase.Convex.cone_isSaddlePointOn_lagrangian_iff`: saddle-point characterization
  `(5.29)`–`(5.31)` (p. 67).
* `AnalysisBase.Convex.cone_zero_gap_and_dual_attainment_of_slater`: strong duality and dual
  attainment under Slater's condition without coercivity (p. 66).
* `AnalysisBase.Convex.cone_primal_optimal_iff_exists_multiplier`: Theorem III.5.1 with `(5.32)`
  (p. 68).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology

namespace AnalysisBase.Convex

/-! ### Private helper lemmas -/

/-- Bipolar characterization `y ∈ K ↔ ∀ q ∈ K*, 0 ≤ q y` for a closed pointed convex cone `K`
(Ekeland and Témam 1999, Chapter III, Section 5, eq. `(5.9)`, p. 63). -/
private theorem mem_cone_of_forall_dual_nonneg {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : PointedCone ℝ Y) (hK_closed : IsClosed (K : Set Y)) {y : Y}
    (h : ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y), 0 ≤ q y) :
    y ∈ K := by
  let Kp : ProperCone ℝ Y := ⟨K, hK_closed⟩
  by_contra hy
  obtain ⟨q, hqK, hqy⟩ := Kp.hyperplane_separation_point (x₀ := y) hy
  have hq_mem : q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) := fun z hz => hqK z hz
  linarith [h q hq_mem]

/-- Weak duality for the cone program: for any `p*` with `-p* ∈ K*`,
`⨅ u ∈ A, (J u - p* (B u)) ≤ ⨅ u ∈ {u ∈ A | -B u ∈ K}, J u`. -/
private theorem cone_weak_duality {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (K : PointedCone ℝ Y) (J : V → ℝ) (B : V → Y)
    {pstar : StrongDual ℝ Y}
    (hpstar : -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y)) :
    (⨅ u ∈ A, ((J u - pstar (B u) : ℝ) : EReal)) ≤
      ⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal) := by
  refine le_iInf₂ fun u hu => ?_
  have hnonneg : 0 ≤ pstar (B u) := by
    have h := hpstar hu.2
    change 0 ≤ (-pstar) (-B u) at h
    simpa [map_neg] using h
  refine (iInf₂_le u hu.1).trans ?_
  rw [EReal.coe_le_coe_iff]
  linarith

/-! ### Main results -/

/-- **Lagrangian of a cone program** (`Cone-Program-Lagrangian-And-Saddle-Point`, Ekeland and
Témam 1999, Chapter III, Section 5, eq. `(5.28)`, p. 67): for the perturbation function `(5.17)`
`Φ(u, p) = if u ∈ A ∧ p - B u ∈ K then (J u : EReal) else ⊤`, its Lagrangian `lagrangian Φ u p*`
equals `⊤` when `u ∉ A`, `((J u - p* (B u) : ℝ) : EReal)` when `u ∈ A` and `-p* ∈ K*`, and `⊥`
when `u ∈ A` and `-p* ∉ K*`. This agrees everywhere with `(5.28)` under footnote `(1)` on p. 67
(`(+∞) ∸ (+∞) = +∞`), whereas Mathlib's `EReal` subtraction evaluates `⊤ - ⊤` to `⊥`. -/
theorem cone_lagrangian_eq {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (K : PointedCone ℝ Y) (J : V → ℝ) (B : V → Y)
    [DecidablePred (fun w : V × Y => w.1 ∈ A ∧ w.2 - B w.1 ∈ K)]
    [DecidablePred (· ∈ A)]
    [DecidablePred (fun pstar : StrongDual ℝ Y =>
      -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y))]
    (u : V) (pstar : StrongDual ℝ Y) :
    lagrangian (fun w : V × Y => if w.1 ∈ A ∧ w.2 - B w.1 ∈ K then (J w.1 : EReal) else ⊤) u pstar =
      if u ∈ A then
        if -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) then
          ((J u - pstar (B u) : ℝ) : EReal)
        else ⊥
      else ⊤ := by
  classical
  unfold lagrangian
  by_cases hu : u ∈ A
  · simp only [hu, ↓reduceIte, true_and]
    by_cases hp : -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y)
    · simp only [hp, ↓reduceIte]
      have hsup :
          (⨆ p : Y, ((pstar p : EReal) - if p - B u ∈ K then (J u : EReal) else ⊤)) =
            ((pstar (B u) - J u : ℝ) : EReal) := by
        refine le_antisymm ?_ ?_
        · refine iSup_le fun p => ?_
          by_cases hK : p - B u ∈ K
          · simp only [hK, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
            have hq : 0 ≤ (-pstar) (p - B u) := hp hK
            simp only [neg_apply, map_sub] at hq
            linarith
          · simp [hK]
        · have h0 : B u - B u ∈ K := by
            rw [sub_self]
            exact K.zero_mem
          have hle := le_iSup
            (fun p : Y => (pstar p : EReal) - if p - B u ∈ K then (J u : EReal) else ⊤) (B u)
          simpa [h0, ← EReal.coe_sub] using hle
      rw [hsup, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
      ring
    · simp only [hp, ↓reduceIte]
      have hnot : ∃ q ∈ K, 0 < pstar q := by
        by_contra hall
        push Not at hall
        apply hp
        intro q hq
        change 0 ≤ (-pstar) q
        simpa using hall q hq
      obtain ⟨q, hqK, hq_pos⟩ := hnot
      have hsup_top :
          (⨆ p : Y, ((pstar p : EReal) - if p - B u ∈ K then (J u : EReal) else ⊤)) = ⊤ := by
        set S : EReal := ⨆ p : Y, ((pstar p : EReal) - if p - B u ∈ K then (J u : EReal) else ⊤)
        by_contra hne
        have hS_le : S ≤ (S.toReal : EReal) := EReal.le_coe_toReal hne
        let M : ℝ := S.toReal
        let t : ℝ := max 0 ((M + 1 + J u - pstar (B u)) / pstar q)
        have ht_nn : 0 ≤ t := le_max_left _ _
        have ht_ge : (M + 1 + J u - pstar (B u)) / pstar q ≤ t := le_max_right _ _
        let p : Y := B u + t • q
        have hpK : p - B u ∈ K := by
          have hsub : p - B u = t • q := by dsimp [p]; abel
          rw [hsub]
          exact K.smul_mem ht_nn hqK
        have hval : M < pstar p - J u := by
          have hlin : pstar p = pstar (B u) + t * pstar q := by
            simp [p, map_add, map_smul, smul_eq_mul]
          have hmul : M + 1 + J u - pstar (B u) ≤ t * pstar q :=
            (div_le_iff₀ hq_pos).mp ht_ge
          linarith
        have hle : ((pstar p - J u : ℝ) : EReal) ≤ S := by
          have h1 := le_iSup
            (fun y : Y => (pstar y : EReal) - if y - B u ∈ K then (J u : EReal) else ⊤) p
          simpa only [hpK, ↓reduceIte, ← EReal.coe_sub] using h1
        exact not_lt_of_ge hS_le (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hval) hle)
      rw [hsup_top]
      rfl
  · simp only [hu, ↓reduceIte, false_and]
    have hsup_bot : (⨆ p : Y, ((pstar p : EReal) - ⊤)) = ⊥ := by
      simp
    rw [hsup_bot]
    rfl

/-- **Saddle-point characterization for a cone program**
(`Cone-Program-Lagrangian-And-Saddle-Point`, Ekeland and Témam 1999, Chapter III, Section 5,
eqs. `(5.29)`–`(5.31)`, p. 67): when `A` is nonempty, `(u_bar, pstar_bar)` is a global saddle point
of the cone-program Lagrangian `lagrangian Φ` on `V × StrongDual ℝ Y` if and only if `u_bar ∈ A`,
`-pstar_bar ∈ K*` (i.e., `pstar_bar ≤ 0`), and
`J u_bar - p* (B u_bar) ≤ J u_bar - pstar_bar (B u_bar) ≤ J u - pstar_bar (B u)` for all `u ∈ A`
and all `p*` with `-p* ∈ K*`. -/
theorem cone_isSaddlePointOn_lagrangian_iff {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (hA_ne : A.Nonempty) (K : PointedCone ℝ Y) (J : V → ℝ) (B : V → Y)
    [DecidablePred (fun w : V × Y => w.1 ∈ A ∧ w.2 - B w.1 ∈ K)]
    (u_bar : V) (pstar_bar : StrongDual ℝ Y) :
    IsSaddlePointOn Set.univ Set.univ
        (lagrangian (fun w : V × Y => if w.1 ∈ A ∧ w.2 - B w.1 ∈ K then (J w.1 : EReal) else ⊤))
        u_bar pstar_bar ↔
      u_bar ∈ A ∧
        -pstar_bar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) ∧
        ∀ u ∈ A, ∀ pstar : StrongDual ℝ Y,
          -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) →
            J u_bar - pstar (B u_bar) ≤ J u_bar - pstar_bar (B u_bar) ∧
              J u_bar - pstar_bar (B u_bar) ≤ J u - pstar_bar (B u) := by
  classical
  let Φ : V × Y → EReal := fun w => if w.1 ∈ A ∧ w.2 - B w.1 ∈ K then (J w.1 : EReal) else ⊤
  have hL : ∀ u pstar, lagrangian Φ u pstar =
      if u ∈ A then
        if -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) then
          ((J u - pstar (B u) : ℝ) : EReal)
        else ⊥
      else ⊤ := cone_lagrangian_eq K J B
  have hzero_dual :
      -(0 : StrongDual ℝ Y) ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) := by
    intro q _
    simp
  constructor
  · intro hsaddle
    have hu_bar : u_bar ∈ A := by
      by_contra hnot
      obtain ⟨u₀, hu₀⟩ := hA_ne
      have hle := hsaddle u₀ (mem_univ u₀) 0 (mem_univ 0)
      rw [hL u_bar 0, hL u₀ pstar_bar] at hle
      simp only [hnot, hu₀, ↓reduceIte] at hle
      split_ifs at hle
      · exact not_le_of_gt (EReal.coe_lt_top _) hle
      · exact not_le_of_gt bot_lt_top hle
    have hp_bar : -pstar_bar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) := by
      by_contra hnot
      have hle := hsaddle u_bar (mem_univ u_bar) 0 (mem_univ 0)
      rw [hL u_bar 0, hL u_bar pstar_bar] at hle
      simp only [hu_bar, hzero_dual, hnot, ↓reduceIte] at hle
      exact not_le_of_gt (EReal.bot_lt_coe _) hle
    refine ⟨hu_bar, hp_bar, fun u hu pstar hpstar => ?_⟩
    have h1 := hsaddle u_bar (mem_univ u_bar) pstar (mem_univ pstar)
    have h2 := hsaddle u (mem_univ u) pstar_bar (mem_univ pstar_bar)
    rw [hL u_bar pstar, hL u_bar pstar_bar] at h1
    rw [hL u_bar pstar_bar, hL u pstar_bar] at h2
    simp only [hu_bar, hu, hpstar, hp_bar, ↓reduceIte, EReal.coe_le_coe_iff] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨hu_bar, hp_bar, hineq⟩ u _ pstar _
    rw [hL u_bar pstar, hL u pstar_bar]
    by_cases hu : u ∈ A
    · by_cases hp : -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y)
      · simp only [hu_bar, hu, hp, hp_bar, ↓reduceIte, EReal.coe_le_coe_iff]
        obtain ⟨h1, h2⟩ := hineq u hu pstar hp
        exact h1.trans h2
      · simp [hu_bar, hp]
    · simp [hu]

/-- **Zero duality gap and dual attainment under Slater's condition**
(`Cone-Strong-Duality-Of-Slater`, Ekeland and Témam 1999, Chapter III, Section 5, Proposition 5.2
stability part, p. 66): under convexity of `A`, `J`, and cone-convexity of `B`, Slater's condition
`(5.24)` `∃ u₀ ∈ A, -B u₀ ∈ interior K`, and finiteness of the primal infimum `(5.14)`, without
requiring reflexivity or coercivity, there exists a dual multiplier `pstar_bar ∈ StrongDual ℝ Y`
with `-pstar_bar ∈ K*` solving the dual problem `(5.23)` and attaining zero duality gap. -/
theorem cone_zero_gap_and_dual_attainment_of_slater {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (hA_conv : Convex ℝ A) (K : PointedCone ℝ Y)
    (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J) (B : V → Y)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ K)
    (hslater : ∃ u₀ ∈ A, -B u₀ ∈ interior (K : Set Y))
    (hfin : (⊥ : EReal) < ⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal)) :
    ∃ pstar_bar : StrongDual ℝ Y,
      -pstar_bar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) ∧
      (∀ pstar : StrongDual ℝ Y,
        -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) →
          (⨅ u ∈ A, ((J u - pstar (B u) : ℝ) : EReal)) ≤
            ⨅ u ∈ A, ((J u - pstar_bar (B u) : ℝ) : EReal)) ∧
      (⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal)) =
        (⨅ u ∈ A, ((J u - pstar_bar (B u) : ℝ) : EReal)) ∧
      (⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal)) =
        ⨆ pstar : StrongDual ℝ Y,
          ⨆ (_ : -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y)),
            ⨅ u ∈ A, ((J u - pstar (B u) : ℝ) : EReal) := by
  let h : Y → EReal := fun p => ⨅ u ∈ {u ∈ A | p - B u ∈ K}, (J u : EReal)
  obtain ⟨_, _, ⟨pstar_bar, hp_bot, hp_top, hsub⟩⟩ :=
    coneValueFunction_proper_convex_supported_of_slater hA_conv K J hJ_conv B hB_conv hslater hfin
  have hh0_eq : h 0 = ⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal) := by
    dsimp [h]
    congr 1 with u
    simp [zero_sub]
  let r : ℝ := (h 0).toReal
  have hr : (r : EReal) = h 0 := EReal.coe_toReal hp_top hp_bot
  have hpstar_dual : -pstar_bar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) := by
    obtain ⟨u₀, hu₀A, hu₀_int⟩ := hslater
    have hu₀K : -B u₀ ∈ K := interior_subset hu₀_int
    intro q hqK
    change 0 ≤ (-pstar_bar) q
    simp only [neg_apply, Left.nonneg_neg_iff]
    by_contra hpos
    push Not at hpos
    let t : ℝ := (J u₀ - r + 1) / pstar_bar q
    have ht_nn : 0 ≤ max t 0 := le_max_right _ _
    have hmem : (max t 0) • q - B u₀ ∈ K := by
      have heq : (max t 0) • q - B u₀ = (max t 0) • q + (-B u₀) := by abel
      rw [heq]
      exact K.add_mem (K.smul_mem ht_nn hqK) hu₀K
    have h1 : h 0 + (pstar_bar ((max t 0) • q - 0) : EReal) ≤ h ((max t 0) • q) :=
      hsub ((max t 0) • q)
    have h2 : h ((max t 0) • q) ≤ (J u₀ : EReal) := iInf₂_le u₀ ⟨hu₀A, hmem⟩
    have h3 : (r : EReal) + ((pstar_bar ((max t 0) • q) : ℝ) : EReal) ≤ (J u₀ : EReal) := by
      rw [hr]
      simpa [sub_zero] using h1.trans h2
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, map_smul, smul_eq_mul] at h3
    have ht_le : t ≤ max t 0 := le_max_left _ _
    have hmul : t * pstar_bar q ≤ max t 0 * pstar_bar q :=
      mul_le_mul_of_nonneg_right ht_le hpos.le
    have ht_calc : t * pstar_bar q = J u₀ - r + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith
  have hprimal_le_dual :
      (⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal)) ≤
        ⨅ u ∈ A, ((J u - pstar_bar (B u) : ℝ) : EReal) := by
    rw [← hh0_eq, ← hr]
    refine le_iInf₂ fun u hu => ?_
    have hmem : B u - B u ∈ K := by
      rw [sub_self]
      exact K.zero_mem
    have h1 : h 0 + (pstar_bar (B u - 0) : EReal) ≤ h (B u) := hsub (B u)
    have h2 : h (B u) ≤ (J u : EReal) := iInf₂_le u ⟨hu, hmem⟩
    have h3 : (r : EReal) + (pstar_bar (B u) : EReal) ≤ (J u : EReal) := by
      rw [hr]
      simpa [sub_zero] using h1.trans h2
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h3
    rw [EReal.coe_le_coe_iff]
    linarith
  have hdual_le_primal :
      (⨅ u ∈ A, ((J u - pstar_bar (B u) : ℝ) : EReal)) ≤
        ⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal) :=
    cone_weak_duality K J B hpstar_dual
  have heq_pstar :
      (⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal)) =
        ⨅ u ∈ A, ((J u - pstar_bar (B u) : ℝ) : EReal) :=
    le_antisymm hprimal_le_dual hdual_le_primal
  have hopt : ∀ pstar : StrongDual ℝ Y,
      -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) →
        (⨅ u ∈ A, ((J u - pstar (B u) : ℝ) : EReal)) ≤
          ⨅ u ∈ A, ((J u - pstar_bar (B u) : ℝ) : EReal) := by
    intro pstar hpstar
    exact (cone_weak_duality K J B hpstar).trans hprimal_le_dual
  have hgap :
      (⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal)) =
        ⨆ pstar : StrongDual ℝ Y,
          ⨆ (_ : -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y)),
            ⨅ u ∈ A, ((J u - pstar (B u) : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [heq_pstar]
      exact le_iSup₂_of_le pstar_bar hpstar_dual le_rfl
    · exact iSup₂_le fun pstar hpstar => cone_weak_duality K J B hpstar
  exact ⟨pstar_bar, hpstar_dual, hopt, heq_pstar, hgap⟩

/-- **Theorem III.5.1: Cone-program multiplier and saddle-point theorem**
(`Cone-Program-Multiplier-Theorem`, Ekeland and Témam 1999, Chapter III, Section 5, p. 68):
under convexity of `A`, `J`, cone-convexity `(5.11)` of `B`, closedness of the cone `K`, Slater's
condition `(5.24)`, and finiteness of the primal infimum `(5.14)`, an element `u_bar ∈ A` solves
`(5.14)` if and only if there exists `pstar_bar ∈ StrongDual ℝ Y` with `-pstar_bar ∈ K*`
(`pstar_bar ≤ 0`) satisfying the saddle-point inequalities `(5.30)`
`J u_bar - p* (B u_bar) ≤ J u_bar - pstar_bar (B u_bar) ≤ J u - pstar_bar (B u)` for all `u ∈ A`
and all `p*` with `-p* ∈ K*`. Moreover, every such `pstar_bar` satisfies the complementary
slackness relation `(5.32)` `pstar_bar (B u_bar) = 0`. -/
theorem cone_primal_optimal_iff_exists_multiplier {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (hA_conv : Convex ℝ A)
    (K : PointedCone ℝ Y) (hK_closed : IsClosed (K : Set Y))
    (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J) (B : V → Y)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ K)
    (hslater : ∃ u₀ ∈ A, -B u₀ ∈ interior (K : Set Y))
    (hfin : (⊥ : EReal) < ⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal))
    {u_bar : V} (hu_bar : u_bar ∈ A) :
    ((-B u_bar ∈ K ∧ ∀ u ∈ A, -B u ∈ K → J u_bar ≤ J u) ↔
      ∃ pstar_bar : StrongDual ℝ Y,
        -pstar_bar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) ∧
        ∀ u ∈ A, ∀ pstar : StrongDual ℝ Y,
          -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) →
            J u_bar - pstar (B u_bar) ≤ J u_bar - pstar_bar (B u_bar) ∧
              J u_bar - pstar_bar (B u_bar) ≤ J u - pstar_bar (B u)) ∧
    (∀ pstar_bar : StrongDual ℝ Y,
      -pstar_bar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) →
      (∀ u ∈ A, ∀ pstar : StrongDual ℝ Y,
        -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) →
          J u_bar - pstar (B u_bar) ≤ J u_bar - pstar_bar (B u_bar) ∧
            J u_bar - pstar_bar (B u_bar) ≤ J u - pstar_bar (B u)) →
      pstar_bar (B u_bar) = 0) := by
  have hzero_dual :
      -(0 : StrongDual ℝ Y) ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) := by
    intro q _
    simp
  have hfeas_and_cs : ∀ pstar_bar : StrongDual ℝ Y,
      -pstar_bar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) →
      (∀ u ∈ A, ∀ pstar : StrongDual ℝ Y,
        -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) →
          J u_bar - pstar (B u_bar) ≤ J u_bar - pstar_bar (B u_bar) ∧
            J u_bar - pstar_bar (B u_bar) ≤ J u - pstar_bar (B u)) →
      -B u_bar ∈ K ∧ pstar_bar (B u_bar) = 0 := by
    intro pstar_bar hp_bar hineq
    have hfeas : -B u_bar ∈ K := by
      refine mem_cone_of_forall_dual_nonneg K hK_closed fun q hq => ?_
      by_contra hneg
      push Not at hneg
      have hpos : 0 < q (B u_bar) := by
        have hqneg : q (-B u_bar) = -q (B u_bar) := map_neg q (B u_bar)
        linarith
      let t : ℝ := max 0 ((-pstar_bar (B u_bar) + 1) / q (B u_bar))
      have ht_nn : 0 ≤ t := le_max_left _ _
      have ht_ge : (-pstar_bar (B u_bar) + 1) / q (B u_bar) ≤ t := le_max_right _ _
      let pstar : StrongDual ℝ Y := -(t • q)
      have hpstar_dual : -pstar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) := by
        intro z hz
        change 0 ≤ (-pstar) z
        simp only [pstar, neg_neg, smul_apply, smul_eq_mul]
        exact mul_nonneg ht_nn (hq hz)
      have h1 := (hineq u_bar hu_bar pstar hpstar_dual).1
      have hp_eval : pstar (B u_bar) = -(t * q (B u_bar)) := by
        simp [pstar, smul_eq_mul]
      rw [hp_eval] at h1
      have hmul : -pstar_bar (B u_bar) + 1 ≤ t * q (B u_bar) :=
        (div_le_iff₀ hpos).mp ht_ge
      linarith
    have hge : 0 ≤ pstar_bar (B u_bar) := by
      have h := hp_bar hfeas
      change 0 ≤ (-pstar_bar) (-B u_bar) at h
      simpa [map_neg] using h
    have hle : pstar_bar (B u_bar) ≤ 0 := by
      have h0 := (hineq u_bar hu_bar 0 hzero_dual).1
      simp only [zero_apply, sub_zero] at h0
      linarith
    exact ⟨hfeas, le_antisymm hle hge⟩
  refine ⟨⟨?_, ?_⟩, fun pstar_bar hp_bar hineq => (hfeas_and_cs pstar_bar hp_bar hineq).2⟩
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨pstar_bar, hp_bar, _, heq_pstar, _⟩ :=
      cone_zero_gap_and_dual_attainment_of_slater hA_conv K J hJ_conv B hB_conv hslater hfin
    have hinf_eq : (⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal)) = (J u_bar : EReal) := by
      refine le_antisymm (iInf₂_le u_bar ⟨hu_bar, hfeas⟩) ?_
      exact le_iInf₂ fun u hu => EReal.coe_le_coe_iff.mpr (hmin u hu.1 hu.2)
    have hle_all : ∀ u ∈ A, J u_bar ≤ J u - pstar_bar (B u) := by
      intro u hu
      have h1 : (J u_bar : EReal) ≤ ((J u - pstar_bar (B u) : ℝ) : EReal) := by
        rw [← hinf_eq, heq_pstar]
        exact iInf₂_le u hu
      exact EReal.coe_le_coe_iff.mp h1
    have hcs : pstar_bar (B u_bar) = 0 := by
      have hge : 0 ≤ pstar_bar (B u_bar) := by
        have h := hp_bar hfeas
        change 0 ≤ (-pstar_bar) (-B u_bar) at h
        simpa [map_neg] using h
      have hle : pstar_bar (B u_bar) ≤ 0 := by linarith [hle_all u_bar hu_bar]
      exact le_antisymm hle hge
    refine ⟨pstar_bar, hp_bar, fun u hu pstar hpstar => ?_⟩
    have hp_ge : 0 ≤ pstar (B u_bar) := by
      have h := hpstar hfeas
      change 0 ≤ (-pstar) (-B u_bar) at h
      simpa [map_neg] using h
    rw [hcs, sub_zero]
    exact ⟨by linarith, hle_all u hu⟩
  · rintro ⟨pstar_bar, hp_bar, hineq⟩
    obtain ⟨hfeas, hcs⟩ := hfeas_and_cs pstar_bar hp_bar hineq
    refine ⟨hfeas, fun u hu huK => ?_⟩
    have h2 := (hineq u hu pstar_bar hp_bar).2
    have hge : 0 ≤ pstar_bar (B u) := by
      have h := hp_bar huK
      change 0 ≤ (-pstar_bar) (-B u) at h
      simpa [map_neg] using h
    rw [hcs, sub_zero] at h2
    linarith

end AnalysisBase.Convex
