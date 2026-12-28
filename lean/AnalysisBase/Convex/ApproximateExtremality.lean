/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Conjugate

/-!
# Approximate Extremality Relations for Minimizing Sequences

This module formalizes Proposition V.1.2 (pp. 121) of I. Ekeland and R. Témam, *Convex Analysis
and Variational Problems* (SIAM, 1999): under zero duality gap `inf 𝒫 = sup 𝒫*` (with finite
common value) and dual attainment at `pstar_bar`, any minimizing sequence `v_m` satisfying
`F(v_m) + G(Λ v_m) = inf 𝒫 + ρ_m` (`0 ≤ ρ_m`) satisfies the approximate extremality relations
`Λ* pstar_bar ∈ ∂_{ρ_m} F(v_m)` and `-pstar_bar ∈ ∂_{ρ_m} G(Λ v_m)`.

## Main results

* `AnalysisBase.Convex.approximate_extremality_of_minimizing_sequence`: Proposition V.1.2 (p. 121).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AnalysisBase.Convex

/-- **Proposition V.1.2: Approximate extremality relations**
(`Approximate-Extremality-Minimizing-Sequence`, Ekeland and Témam 1999, Chapter V, Section 1.2,
p. 121, eqs. `(1.22)`–`(1.28)`): let `V` and `Y` be real normed spaces, `Λ : V →L[ℝ] Y`, and
`F : V → EReal`, `G : Y → EReal` proper functionals (in particular `F ∈ Γ₀(V)`, `G ∈ Γ₀(Y)`).
Assume that `inf 𝒫 = ⨅ v, F v + G (Λ v)` is finite (made explicit here, as the book uses it
silently), `inf 𝒫 = ⨆ q, -F*(Λ* q) - G*(-q)` `(1.22)`, and `pstar_bar` attains the dual supremum
`(1.23)`. Then any sequence `(v_m)` satisfying `F (v_m) + G (Λ (v_m)) = inf 𝒫 + ρ_m` with
`0 ≤ ρ_m` satisfies `Λ* pstar_bar ∈ ∂_{ρ_m} F (v_m)` `(1.27)` and
`-pstar_bar ∈ ∂_{ρ_m} G (Λ (v_m))` `(1.28)` for every `m`. -/
theorem approximate_extremality_of_minimizing_sequence {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : V → EReal) (G : Y → EReal) (hF : IsProper F) (hG : IsProper G)
    (Λ : V →L[ℝ] Y)
    (hfin_bot : (⨅ v : V, F v + G (Λ v)) ≠ ⊥)
    (hfin_top : (⨅ v : V, F v + G (Λ v)) ≠ ⊤)
    (hgap : (⨅ v : V, F v + G (Λ v)) =
      ⨆ q : StrongDual ℝ Y, -conjugate F (q.comp Λ) - conjugate G (-q))
    {pstar_bar : StrongDual ℝ Y}
    (hdual_sol : -conjugate F (pstar_bar.comp Λ) - conjugate G (-pstar_bar) =
      ⨆ q : StrongDual ℝ Y, -conjugate F (q.comp Λ) - conjugate G (-q))
    {v : ℕ → V} {ρ : ℕ → ℝ} (hρ_nn : ∀ m, 0 ≤ ρ m)
    (hmin : ∀ m, F (v m) + G (Λ (v m)) = (⨅ w : V, F w + G (Λ w)) + (ρ m : EReal)) :
    ∀ m,
      (F (v m) ≠ ⊥ ∧ F (v m) ≠ ⊤ ∧
        ∀ w : V, F (v m) + ((pstar_bar.comp Λ) (w - v m) : EReal) ≤ F w + (ρ m : EReal)) ∧
      (G (Λ (v m)) ≠ ⊥ ∧ G (Λ (v m)) ≠ ⊤ ∧
        ∀ y : Y, G (Λ (v m)) + ((-pstar_bar) (y - Λ (v m)) : EReal) ≤ G y + (ρ m : EReal)) := by
  have _ := hρ_nn
  set infP : EReal := ⨅ w : V, F w + G (Λ w)
  let r₀ : ℝ := infP.toReal
  have hr₀ : (r₀ : EReal) = infP := EReal.coe_toReal hfin_top hfin_bot
  have hdual_eq : -conjugate F (pstar_bar.comp Λ) - conjugate G (-pstar_bar) = (r₀ : EReal) :=
    hdual_sol.trans (hgap.symm.trans hr₀.symm)
  have hcF_bot : conjugate F (pstar_bar.comp Λ) ≠ ⊥ := conjugate_ne_bot _ hF _
  have hcG_bot : conjugate G (-pstar_bar) ≠ ⊥ := conjugate_ne_bot _ hG _
  have hcF_top : conjugate F (pstar_bar.comp Λ) ≠ ⊤ := by
    intro htop
    rw [htop] at hdual_eq
    have hbot : (-(⊤ : EReal)) - conjugate G (-pstar_bar) = ⊥ := by
      change (⊥ : EReal) + (-conjugate G (-pstar_bar)) = ⊥
      exact EReal.bot_add _
    rw [hbot] at hdual_eq
    exact EReal.coe_ne_bot r₀ hdual_eq.symm
  have hcG_top : conjugate G (-pstar_bar) ≠ ⊤ := by
    intro htop
    rw [htop] at hdual_eq
    have hbot : -conjugate F (pstar_bar.comp Λ) - (⊤ : EReal) = ⊥ := by
      change -conjugate F (pstar_bar.comp Λ) + (⊥ : EReal) = ⊥
      exact EReal.add_bot _
    rw [hbot] at hdual_eq
    exact EReal.coe_ne_bot r₀ hdual_eq.symm
  let cF : ℝ := (conjugate F (pstar_bar.comp Λ)).toReal
  let cG : ℝ := (conjugate G (-pstar_bar)).toReal
  have hcF : (cF : EReal) = conjugate F (pstar_bar.comp Λ) := EReal.coe_toReal hcF_top hcF_bot
  have hcG : (cG : EReal) = conjugate G (-pstar_bar) := EReal.coe_toReal hcG_top hcG_bot
  have hr₀_eq : -cF - cG = r₀ := by
    have h := hdual_eq
    rw [← hcF, ← hcG, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h
    exact h
  intro m
  have hFm_bot : F (v m) ≠ ⊥ := hF.1 (v m)
  have hGm_bot : G (Λ (v m)) ≠ ⊥ := hG.1 (Λ (v m))
  have hsum_eq : F (v m) + G (Λ (v m)) = ((r₀ + ρ m : ℝ) : EReal) := by
    rw [hmin m, ← hr₀, ← EReal.coe_add]
  have hFm_top : F (v m) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot hGm_bot] at hsum_eq
    exact EReal.coe_ne_top (r₀ + ρ m) hsum_eq.symm
  have hGm_top : G (Λ (v m)) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.add_top_of_ne_bot hFm_bot] at hsum_eq
    exact EReal.coe_ne_top (r₀ + ρ m) hsum_eq.symm
  let a : ℝ := (F (v m)).toReal
  let b : ℝ := (G (Λ (v m))).toReal
  have ha : (a : EReal) = F (v m) := EReal.coe_toReal hFm_top hFm_bot
  have hb : (b : EReal) = G (Λ (v m)) := EReal.coe_toReal hGm_top hGm_bot
  have hab : a + b = -cF - cG + ρ m := by
    have h := hsum_eq
    rw [← ha, ← hb, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    linarith
  have hfy_F : (pstar_bar.comp Λ) (v m) - a ≤ cF := by
    have hle := le_iSup (fun w : V => ((pstar_bar.comp Λ) w : EReal) - F w) (v m)
    change ((pstar_bar.comp Λ) (v m) : EReal) - F (v m) ≤ conjugate F (pstar_bar.comp Λ) at hle
    rw [← ha, ← hcF, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    exact hle
  have hfy_G : (-pstar_bar) (Λ (v m)) - b ≤ cG := by
    have hle := le_iSup (fun y : Y => ((-pstar_bar) y : EReal) - G y) (Λ (v m))
    change ((-pstar_bar) (Λ (v m)) : EReal) - G (Λ (v m)) ≤ conjugate G (-pstar_bar) at hle
    rw [← hb, ← hcG, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    exact hle
  have hpair_eq : (pstar_bar.comp Λ) (v m) + (-pstar_bar) (Λ (v m)) = 0 := by
    simp [ContinuousLinearMap.comp_apply]
  have hgap_F : a + cF - (pstar_bar.comp Λ) (v m) ≤ ρ m := by linarith
  have hgap_G : b + cG - (-pstar_bar) (Λ (v m)) ≤ ρ m := by linarith
  refine ⟨⟨hFm_bot, hFm_top, fun w => ?_⟩, ⟨hGm_bot, hGm_top, fun y => ?_⟩⟩
  · rcases eq_or_ne (F w) ⊤ with htop | hntop
    · rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · let fw : ℝ := (F w).toReal
      have hfw : (fw : EReal) = F w := EReal.coe_toReal hntop (hF.1 w)
      have hfy_w : (pstar_bar.comp Λ) w - fw ≤ cF := by
        have hle := le_iSup (fun z : V => ((pstar_bar.comp Λ) z : EReal) - F z) w
        change ((pstar_bar.comp Λ) w : EReal) - F w ≤ conjugate F (pstar_bar.comp Λ) at hle
        rw [← hfw, ← hcF, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
        exact hle
      rw [← ha, ← hfw, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, map_sub]
      linarith
  · rcases eq_or_ne (G y) ⊤ with htop | hntop
    · rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · let gy : ℝ := (G y).toReal
      have hgy : (gy : EReal) = G y := EReal.coe_toReal hntop (hG.1 y)
      have hfy_y : (-pstar_bar) y - gy ≤ cG := by
        have hle := le_iSup (fun z : Y => ((-pstar_bar) z : EReal) - G z) y
        change ((-pstar_bar) y : EReal) - G y ≤ conjugate G (-pstar_bar) at hle
        rw [← hgy, ← hcG, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
        exact hle
      rw [← hb, ← hgy, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, map_sub]
      linarith

end AnalysisBase.Convex
