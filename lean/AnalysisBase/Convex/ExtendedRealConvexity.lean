/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Convexity and lower semicontinuity of extended-real functions without properness

This module establishes the elementary characterizations and closure properties of convexity,
lower semicontinuity, and lower semicontinuous regularization for arbitrary extended-real functions
`F : E → EReal` (including improper functions taking `⊥` or identically `⊤`), following
I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter I,
Section 2, Propositions 2.1–2.3 and Corollary 2.1 (printed pp. 7–10).

## Main declarations

* `AnalysisBase.Convex.erealAddUpper`: upper addition on `EReal` (`⊤ + ⊥ = ⊥ + ⊤ = ⊤`,
  Ekeland–Témam, Proposition I.2.2(ii), p. 9).
* `AnalysisBase.Convex.ERealConvex`: convexity of `F : E → EReal` via inequality (2.1)
  (Ekeland–Témam, Definition I.2.1, p. 7).
* `AnalysisBase.Convex.erealConvex_iff_convex_realEpigraph`: Proposition I.2.1, p. 9
  (`EReal-Convex-Iff-Convex-Epigraph`).
* `AnalysisBase.Convex.erealConvex_pos_smul`, `AnalysisBase.Convex.erealConvex_add_upper`,
  `AnalysisBase.Convex.erealConvex_iSup`: Proposition I.2.2(i)–(iii), p. 9
  (`EReal-Convex-Operations`).
* `AnalysisBase.Convex.lowerSemicontinuous_iff_isClosed_realEpigraph`: Proposition I.2.3, p. 10
  (`EReal-Lsc-Iff-Closed-Epigraph`).
* `AnalysisBase.Convex.lscRegularization`: lower semicontinuous regularization `F̄`
  (Ekeland–Témam, §I.2.2, p. 10).
* `AnalysisBase.Convex.realEpigraph_lscRegularization`,
  `AnalysisBase.Convex.lscRegularization_eq_liminf`: Corollary I.2.1, eqs. (2.10)–(2.11), p. 10
  (`Lsc-Regularization-Epigraph-Liminf`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology

namespace AnalysisBase.Convex

/-! ### Extended-real convexity and epigraph characterization (Propositions I.2.1–I.2.2) -/

/-- **Upper addition on `EReal`** (I. Ekeland and R. Témam, *Convex Analysis and Variational
Problems*, Ch. I, §2.1, Proposition 2.2(ii), printed p. 9). Agrees with `a + b` on `EReal`,
except that `⊤` and `⊥` sum to `⊤` rather than Mathlib's default `⊥`. -/
noncomputable def erealAddUpper (a b : EReal) : EReal :=
  if (a = ⊤ ∧ b = ⊥) ∨ (a = ⊥ ∧ b = ⊤) then ⊤ else a + b

private lemma ereal_eq_bot_of_forall_le_coe {x : EReal} (h : ∀ r : ℝ, x ≤ (r : EReal)) :
    x = ⊥ := by
  induction x using EReal.rec with
  | bot => rfl
  | coe a =>
    have hle := EReal.coe_le_coe_iff.mp (h (a - 1))
    linarith
  | top =>
    exact absurd (h 0) (not_le.mpr (EReal.coe_lt_top 0))

private lemma ereal_coe_mul_le_mul {t : ℝ} (ht : 0 ≤ t) {a b : EReal} (hab : a ≤ b) :
    (t : EReal) * a ≤ (t : EReal) * b := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · induction a using EReal.rec with
    | bot =>
      rw [EReal.coe_mul_bot_of_pos htpos]
      exact bot_le
    | top =>
      have hb : b = ⊤ := top_unique hab
      rw [hb]
    | coe x =>
      induction b using EReal.rec with
      | bot => exact absurd hab (not_le.mpr (EReal.bot_lt_coe x))
      | top =>
        rw [EReal.coe_mul_top_of_pos htpos]
        exact le_top
      | coe y =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) ht

/-- **Convexity via the real epigraph** (`EReal-Convex-Iff-Convex-Epigraph`, I. Ekeland and
R. Témam, *Convex Analysis and Variational Problems*, Ch. I, §2.1, Proposition 2.1, printed p. 9).
An arbitrary function `F : E → EReal` on a real vector space is convex (`ERealConvex F`) if and
only if its real epigraph `{z : E × ℝ | F z.1 ≤ (z.2 : EReal)}` is convex. -/
theorem erealConvex_iff_convex_realEpigraph {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → EReal) :
    ERealConvex F ↔ Convex ℝ {z : E × ℝ | F z.1 ≤ (z.2 : EReal)} := by
  constructor
  · intro hF p hp q hq a b ha hb hab
    have hFu_ne_top : F p.1 ≠ ⊤ := (hp.trans_lt (EReal.coe_lt_top p.2)).ne
    have hFv_ne_top : F q.1 ≠ ⊤ := (hq.trans_lt (EReal.coe_lt_top q.2)).ne
    have hb_eq : b = 1 - a := by linarith
    have ha_le : a ≤ 1 := by linarith
    have hineq := hF p.1 q.1 a ha ha_le (fun h => hFu_ne_top h.1) (fun h => hFv_ne_top h.2)
    have h1 : (a : EReal) * F p.1 ≤ (a : EReal) * (p.2 : EReal) := ereal_coe_mul_le_mul ha hp
    have h2 : ((1 - a : ℝ) : EReal) * F q.1 ≤ ((1 - a : ℝ) : EReal) * (q.2 : EReal) :=
      ereal_coe_mul_le_mul (by linarith) hq
    have h3 : (a : EReal) * F p.1 + ((1 - a : ℝ) : EReal) * F q.1 ≤
        ((a * p.2 + b * q.2 : ℝ) : EReal) := by
      calc (a : EReal) * F p.1 + ((1 - a : ℝ) : EReal) * F q.1
          ≤ (a : EReal) * (p.2 : EReal) + ((1 - a : ℝ) : EReal) * (q.2 : EReal) :=
            add_le_add h1 h2
        _ = ((a * p.2 + b * q.2 : ℝ) : EReal) := by
            rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, hb_eq]
    change F (a • p.1 + b • q.1) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    rw [hb_eq]
    exact hineq.trans (by simpa [hb_eq] using h3)
  · intro hconv u v t ht0 ht1 hnot1 hnot2
    rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
    · simp
    rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
    · simp
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1_lt
    -- Handle cases where `F u = ⊤` or `F v = ⊤`
    by_cases hFu_top : F u = ⊤
    · have hFv_ne_bot : F v ≠ ⊥ := fun h => hnot1 ⟨hFu_top, h⟩
      have hmul1 : (t : EReal) * F u = ⊤ := by
        rw [hFu_top, EReal.coe_mul_top_of_pos ht0_pos]
      have hmul2 : ((1 - t : ℝ) : EReal) * F v ≠ ⊥ := by
        induction hFv : F v using EReal.rec with
        | bot => exact absurd hFv hFv_ne_bot
        | coe b =>
          rw [← EReal.coe_mul]
          exact EReal.coe_ne_bot _
        | top =>
          rw [EReal.coe_mul_top_of_pos h1t_pos]
          exact top_ne_bot
      rw [hmul1, EReal.top_add_of_ne_bot hmul2]
      exact le_top
    by_cases hFv_top : F v = ⊤
    · have hFu_ne_bot : F u ≠ ⊥ := fun h => hnot2 ⟨h, hFv_top⟩
      have hmul2 : ((1 - t : ℝ) : EReal) * F v = ⊤ := by
        rw [hFv_top, EReal.coe_mul_top_of_pos h1t_pos]
      have hmul1 : (t : EReal) * F u ≠ ⊥ := by
        induction hFu : F u using EReal.rec with
        | bot => exact absurd hFu hFu_ne_bot
        | coe a =>
          rw [← EReal.coe_mul]
          exact EReal.coe_ne_bot _
        | top =>
          rw [EReal.coe_mul_top_of_pos ht0_pos]
          exact top_ne_bot
      rw [hmul2, EReal.add_top_of_ne_bot hmul1]
      exact le_top
    -- Now neither `F u` nor `F v` is `⊤`
    induction hFu : F u using EReal.rec with
    | top => exact absurd hFu hFu_top
    | bot =>
      have hmul1 : (t : EReal) * (⊥ : EReal) = ⊥ := EReal.coe_mul_bot_of_pos ht0_pos
      rw [hmul1, EReal.bot_add]
      have hFv_le : ∃ b : ℝ, F v ≤ (b : EReal) := by
        induction hFv : F v using EReal.rec with
        | top => exact absurd hFv hFv_top
        | bot => exact ⟨0, bot_le⟩
        | coe b => exact ⟨b, le_rfl⟩
      obtain ⟨b, hb⟩ := hFv_le
      have heq_bot : F (t • u + (1 - t) • v) = ⊥ := by
        refine ereal_eq_bot_of_forall_le_coe fun r => ?_
        set a : ℝ := (r - (1 - t) * b) / t
        have hmem := hconv (x := (u, a)) (by simp [hFu]) (y := (v, b)) hb ht0 h1t_pos.le
          (by ring)
        have hval : t * a + (1 - t) * b = r := by
          dsimp only [a]
          field_simp [ht0_pos.ne']
          ring
        simpa [hval] using hmem
      rw [heq_bot]
    | coe a =>
      induction hFv : F v using EReal.rec with
      | top => exact absurd hFv hFv_top
      | bot =>
        have hmul2 : ((1 - t : ℝ) : EReal) * (⊥ : EReal) = ⊥ := EReal.coe_mul_bot_of_pos h1t_pos
        rw [hmul2, EReal.add_bot]
        have heq_bot : F (t • u + (1 - t) • v) = ⊥ := by
          refine ereal_eq_bot_of_forall_le_coe fun r => ?_
          set b : ℝ := (r - t * a) / (1 - t)
          have hmem := hconv (x := (u, a)) (by simp [hFu]) (y := (v, b)) (by simp [hFv])
            ht0 h1t_pos.le (by ring)
          have hval : t * a + (1 - t) * b = r := by
            dsimp only [b]
            field_simp [h1t_pos.ne']
            ring
          simpa [hval] using hmem
        rw [heq_bot]
      | coe b =>
        have hmem := hconv (x := (u, a)) (by simp [hFu]) (y := (v, b)) (by simp [hFv])
          ht0 h1t_pos.le (by ring)
        rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
        exact hmem

/-- **Positive scalar multiplication preserves extended-real convexity**
(`EReal-Convex-Operations`, I. Ekeland and R. Témam, *Convex Analysis and Variational Problems*,
Ch. I, §2.1, Proposition 2.2(i), printed p. 9). -/
theorem erealConvex_pos_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → EReal} (hF : ERealConvex F) {c : ℝ} (hc : 0 < c) :
    ERealConvex (fun u => (c : EReal) * F u) := by
  rw [erealConvex_iff_convex_realEpigraph] at hF ⊢
  intro p hp q hq a b ha hb hab
  have hle_iff : ∀ (x : E) (r : ℝ),
      (c : EReal) * F x ≤ (r : EReal) ↔ F x ≤ ((r / c : ℝ) : EReal) := by
    intro x r
    induction hFx : F x using EReal.rec with
    | bot => simp [EReal.coe_mul_bot_of_pos hc]
    | top => simp [EReal.coe_mul_top_of_pos hc]
    | coe s =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_div_iff₀' hc]
  have hp' : F p.1 ≤ ((p.2 / c : ℝ) : EReal) := (hle_iff p.1 p.2).mp hp
  have hq' : F q.1 ≤ ((q.2 / c : ℝ) : EReal) := (hle_iff q.1 q.2).mp hq
  have hmem := hF (x := (p.1, p.2 / c)) hp' (y := (q.1, q.2 / c)) hq' ha hb hab
  change (c : EReal) * F (a • p.1 + b • q.1) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
  rw [hle_iff]
  have hdiv : a * (p.2 / c) + b * (q.2 / c) = (a * p.2 + b * q.2) / c := by ring
  simpa [hdiv] using hmem

private lemma erealAddUpper_le_coe_iff {x y : EReal} {r : ℝ} :
    erealAddUpper x y ≤ (r : EReal) ↔
      ∃ r₁ r₂ : ℝ, x ≤ (r₁ : EReal) ∧ y ≤ (r₂ : EReal) ∧ r₁ + r₂ = r := by
  constructor
  · intro h
    by_cases hx : x = ⊤
    · by_cases hy : y = ⊥
      · simp [erealAddUpper, hx, hy] at h
      · have htop : erealAddUpper x y = ⊤ := by
          simp [erealAddUpper, hx, hy, EReal.top_add_of_ne_bot hy]
        rw [htop] at h
        exact absurd h (not_le.mpr (EReal.coe_lt_top r))
    by_cases hy : y = ⊤
    · by_cases hx' : x = ⊥
      · simp [erealAddUpper, hx', hy] at h
      · have htop : erealAddUpper x y = ⊤ := by
          simp [erealAddUpper, hx', hy, EReal.add_top_of_ne_bot hx']
        rw [htop] at h
        exact absurd h (not_le.mpr (EReal.coe_lt_top r))
    induction x using EReal.rec with
    | top => exact absurd rfl hx
    | bot =>
      induction y using EReal.rec with
      | top => exact absurd rfl hy
      | bot => exact ⟨r, 0, bot_le, bot_le, add_zero r⟩
      | coe b => exact ⟨r - b, b, bot_le, le_rfl, sub_add_cancel r b⟩
    | coe a =>
      induction y using EReal.rec with
      | top => exact absurd rfl hy
      | bot => exact ⟨a, r - a, le_rfl, bot_le, add_sub_cancel a r⟩
      | coe b =>
        have hadd : erealAddUpper (a : EReal) (b : EReal) = ((a + b : ℝ) : EReal) := by
          simp [erealAddUpper, ← EReal.coe_add]
        rw [hadd, EReal.coe_le_coe_iff] at h
        exact ⟨a, r - a, le_rfl, EReal.coe_le_coe_iff.mpr (by linarith), add_sub_cancel a r⟩
  · rintro ⟨r₁, r₂, h₁, h₂, rfl⟩
    have hx : x ≠ ⊤ := (h₁.trans_lt (EReal.coe_lt_top r₁)).ne
    have hy : y ≠ ⊤ := (h₂.trans_lt (EReal.coe_lt_top r₂)).ne
    have heq : erealAddUpper x y = x + y := by simp [erealAddUpper, hx, hy]
    rw [heq, EReal.coe_add]
    exact add_le_add h₁ h₂

/-- **Upper addition preserves extended-real convexity** (`EReal-Convex-Operations`, I. Ekeland and
R. Témam, *Convex Analysis and Variational Problems*, Ch. I, §2.1, Proposition 2.2(ii),
printed p. 9). -/
theorem erealConvex_add_upper {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F G : E → EReal} (hF : ERealConvex F) (hG : ERealConvex G) :
    ERealConvex (fun u => erealAddUpper (F u) (G u)) := by
  rw [erealConvex_iff_convex_realEpigraph] at hF hG ⊢
  intro p hp q hq a b ha hb hab
  obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq⟩ := erealAddUpper_le_coe_iff.mp hp
  obtain ⟨q₁, q₂, hq₁, hq₂, hq_eq⟩ := erealAddUpper_le_coe_iff.mp hq
  have h1 := hF (x := (p.1, p₁)) hp₁ (y := (q.1, q₁)) hq₁ ha hb hab
  have h2 := hG (x := (p.1, p₂)) hp₂ (y := (q.1, q₂)) hq₂ ha hb hab
  change erealAddUpper (F (a • p.1 + b • q.1)) (G (a • p.1 + b • q.1)) ≤
    ((a * p.2 + b * q.2 : ℝ) : EReal)
  rw [erealAddUpper_le_coe_iff]
  refine ⟨a * p₁ + b * q₁, a * p₂ + b * q₂, h1, h2, ?_⟩
  rw [← hp_eq, ← hq_eq]
  ring

/-- **Pointwise supremum preserves extended-real convexity** (`EReal-Convex-Operations`, I. Ekeland
and R. Témam, *Convex Analysis and Variational Problems*, Ch. I, §2.1, Proposition 2.2(iii),
printed p. 9). -/
theorem erealConvex_iSup {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {F : ι → E → EReal} (hF : ∀ i, ERealConvex (F i)) :
    ERealConvex (fun u => ⨆ i, F i u) := by
  rw [erealConvex_iff_convex_realEpigraph]
  have heq : {z : E × ℝ | (⨆ i, F i z.1) ≤ (z.2 : EReal)} =
      ⋂ i : ι, {z : E × ℝ | F i z.1 ≤ (z.2 : EReal)} := by
    ext z
    simp
  rw [heq]
  exact convex_iInter fun i => (erealConvex_iff_convex_realEpigraph (F i)).mp (hF i)

/-! ### Lower semicontinuity and lower semicontinuous regularization (Prop. I.2.3 & Cor. I.2.1) -/

/-- **Lower semicontinuity via closedness of the real epigraph** (`EReal-Lsc-Iff-Closed-Epigraph`,
I. Ekeland and R. Témam, *Convex Analysis and Variational Problems*, Ch. I, §2.2, Proposition 2.3,
printed p. 10).
On any topological space `E`, an arbitrary function `F : E → EReal` (not assumed proper) is lower
semicontinuous if and only if its real epigraph `{z : E × ℝ | F z.1 ≤ (z.2 : EReal)}` is closed
in `E × ℝ`. -/
theorem lowerSemicontinuous_iff_isClosed_realEpigraph {E : Type*} [TopologicalSpace E]
    (F : E → EReal) :
    LowerSemicontinuous F ↔ IsClosed {z : E × ℝ | F z.1 ≤ (z.2 : EReal)} := by
  constructor
  · intro h
    exact h.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  · intro h
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y using EReal.rec with
    | top => simp
    | coe r =>
      exact h.preimage (continuous_id.prodMk (continuous_const : Continuous fun _ : E => r))
    | bot =>
      have heq : F ⁻¹' Set.Iic (⊥ : EReal) = ⋂ r : ℝ, {x : E | F x ≤ (r : EReal)} := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
        exact ⟨fun hx r => hx.trans bot_le, fun hx => (ereal_eq_bot_of_forall_le_coe hx).le⟩
      rw [heq]
      exact isClosed_iInter fun r =>
        h.preimage (continuous_id.prodMk (continuous_const : Continuous fun _ : E => r))

/-- **Lower semicontinuous regularization** (`Lsc-Regularization`, I. Ekeland and R. Témam,
*Convex Analysis and Variational Problems*, Ch. I, §2.2, printed p. 10).
The largest lower semicontinuous minorant `F̄` of `F : E → EReal`, defined as the pointwise
supremum of all lower semicontinuous functions `G ≤ F`. -/
noncomputable def lscRegularization {E : Type*} [TopologicalSpace E] (F : E → EReal) (u : E) :
    EReal :=
  ⨆ (G : {G : E → EReal // LowerSemicontinuous G ∧ G ≤ F}), G.1 u

private lemma lowerSemicontinuous_lscRegularization {E : Type*} [TopologicalSpace E]
    (F : E → EReal) :
    LowerSemicontinuous (lscRegularization F) :=
  lowerSemicontinuous_iSup fun G => G.2.1

private lemma lscRegularization_le {E : Type*} [TopologicalSpace E] (F : E → EReal) :
    lscRegularization F ≤ F :=
  fun u => iSup_le fun G => G.2.2 u

private lemma le_lscRegularization {E : Type*} [TopologicalSpace E] {F G : E → EReal}
    (hGlsc : LowerSemicontinuous G) (hGF : G ≤ F) :
    G ≤ lscRegularization F :=
  fun u => le_iSup (fun H : {H : E → EReal // LowerSemicontinuous H ∧ H ≤ F} => H.1 u)
    ⟨G, hGlsc, hGF⟩

/-- **Epigraph of the lower semicontinuous regularization** (`Lsc-Regularization-Epigraph-Liminf`,
I. Ekeland and R. Témam, *Convex Analysis and Variational Problems*, Ch. I, §2.2, Corollary 2.1,
eq. (2.10), printed p. 10).
For any `F : E → EReal` on a topological space `E`, the real epigraph of `lscRegularization F`
equals the closure of the real epigraph of `F` in `E × ℝ`. -/
theorem realEpigraph_lscRegularization {E : Type*} [TopologicalSpace E] (F : E → EReal) :
    {z : E × ℝ | lscRegularization F z.1 ≤ (z.2 : EReal)} =
      closure {z : E × ℝ | F z.1 ≤ (z.2 : EReal)} := by
  set epiF : Set (E × ℝ) := {z : E × ℝ | F z.1 ≤ (z.2 : EReal)}
  apply Subset.antisymm
  · -- Define `G u = ⨅ (a : ℝ) (_ : (u, a) ∈ closure epiF), (a : EReal)`
    let G : E → EReal := fun u => ⨅ (a : ℝ) (_ : (u, a) ∈ closure epiF), (a : EReal)
    -- `closure epiF` is upward-closed in the real coordinate
    have hup : ∀ {u : E} {a b : ℝ}, (u, a) ∈ closure epiF → a ≤ b → (u, b) ∈ closure epiF := by
      intro u a b hua hab
      let shift : E × ℝ → E × ℝ := fun p => (p.1, p.2 + (b - a))
      have hcont : Continuous shift := continuous_fst.prodMk (continuous_snd.add continuous_const)
      have hmaps : MapsTo shift epiF epiF := fun p hp => by
        change F p.1 ≤ ((p.2 + (b - a) : ℝ) : EReal)
        exact hp.trans (EReal.coe_le_coe_iff.mpr (by linarith))
      have hcl := hmaps.closure hcont hua
      simpa [shift] using hcl
    -- `epi G = closure epiF`
    have hepiG : {z : E × ℝ | G z.1 ≤ (z.2 : EReal)} = closure epiF := by
      ext ⟨u, a⟩
      constructor
      · intro hGa
        have hseq : ∀ n : ℕ, (u, a + (1 : ℝ) / ((n : ℝ) + 1)) ∈ closure epiF := by
          intro n
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hlt : G u < ((a + 1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
            hGa.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
          dsimp only [G] at hlt
          rw [iInf_lt_iff] at hlt
          obtain ⟨c, hlt⟩ := hlt
          rw [iInf_lt_iff] at hlt
          obtain ⟨hc, hca⟩ := hlt
          exact hup hc (EReal.coe_lt_coe_iff.mp hca).le
        have htend : Tendsto (fun n : ℕ => (u, a + (1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (u, a)) := by
          refine tendsto_const_nhds.prodMk_nhds ?_
          have hadd := (tendsto_const_nhds (x := a)).add tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [add_zero] using hadd
        exact isClosed_closure.mem_of_tendsto htend (Eventually.of_forall hseq)
      · intro hua
        exact iInf₂_le (f := fun (c : ℝ) (_ : (u, c) ∈ closure epiF) => (c : EReal)) a hua
    have hGlsc : LowerSemicontinuous G :=
      (lowerSemicontinuous_iff_isClosed_realEpigraph G).mpr (hepiG.symm ▸ isClosed_closure)
    have hGF : G ≤ F := by
      intro u
      induction hFu : F u using EReal.rec with
      | top => exact le_top
      | coe a =>
        have hua : (u, a) ∈ closure epiF := subset_closure (by simp [epiF, hFu])
        exact iInf₂_le (f := fun (c : ℝ) (_ : (u, c) ∈ closure epiF) => (c : EReal)) a hua
      | bot =>
        have hbot : ∀ r : ℝ, G u ≤ (r : EReal) := fun r =>
          iInf₂_le (f := fun (c : ℝ) (_ : (u, c) ∈ closure epiF) => (c : EReal)) r
            (subset_closure (show F u ≤ (r : EReal) by rw [hFu]; exact bot_le))
        exact (ereal_eq_bot_of_forall_le_coe hbot).le
    have hG_le : G ≤ lscRegularization F := le_lscRegularization hGlsc hGF
    intro z hz
    rw [← hepiG]
    exact (hG_le z.1).trans hz
  · have hclosed : IsClosed {z : E × ℝ | lscRegularization F z.1 ≤ (z.2 : EReal)} :=
      (lowerSemicontinuous_iff_isClosed_realEpigraph (lscRegularization F)).mp
        (lowerSemicontinuous_lscRegularization F)
    refine closure_minimal (fun z hz => (lscRegularization_le F z.1).trans hz) hclosed

/-- **Liminf formula for the lower semicontinuous regularization**
(`Lsc-Regularization-Epigraph-Liminf`, I. Ekeland and R. Témam, *Convex Analysis and Variational
Problems*, Ch. I, §2.2, Corollary 2.1, eq. (2.11), printed p. 10).
For any `F : E → EReal` on a topological space `E` and any `u : E`,
`lscRegularization F u = Filter.liminf F (𝓝 u)`. -/
theorem lscRegularization_eq_liminf {E : Type*} [TopologicalSpace E] (F : E → EReal) (u : E) :
    lscRegularization F u = Filter.liminf F (nhds u) := by
  apply le_antisymm
  · -- `F̄(u) ≤ liminf_{v → u} F(v)` from l.s.c. of `F̄` and `F̄ ≤ F`
    by_contra! hlt
    obtain ⟨b, hb1, hb2⟩ := exists_between hlt
    have hev : ∀ᶠ v in 𝓝 u, b < F v := by
      filter_upwards [(lowerSemicontinuous_lscRegularization F u) b hb2] with v hv
      exact hv.trans_le (lscRegularization_le F v)
    have hle : b ≤ Filter.liminf F (𝓝 u) :=
      Filter.le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ h => h.le)
    exact not_le.mpr hb1 hle
  · -- `liminf_{v → u} F(v) ≤ F̄(u)` via `epi F̄ = closure (epi F)`
    by_contra! hlt
    obtain ⟨b, hb1, hb2⟩ := exists_between hlt
    induction b using EReal.rec with
    | bot => exact absurd hb1 (not_lt.mpr bot_le)
    | top => exact absurd hb2 (not_lt.mpr le_top)
    | coe r =>
      have hmem : (u, r) ∈ closure {z : E × ℝ | F z.1 ≤ (z.2 : EReal)} := by
        rw [← realEpigraph_lscRegularization]
        exact hb1.le
      obtain ⟨c, hc1, hc2⟩ := exists_between hb2
      induction c using EReal.rec with
      | bot => exact absurd hc1 (not_lt.mpr bot_le)
      | top => exact absurd hc2 (not_lt.mpr le_top)
      | coe s =>
        have hrs : r < s := EReal.coe_lt_coe_iff.mp hc1
        have hfreq : ∃ᶠ v in 𝓝 u, F v ≤ (s : EReal) := by
          rw [Filter.frequently_iff]
          intro U hU
          have hprod : U ×ˢ Set.Iio s ∈ 𝓝 (u, r) :=
            prod_mem_nhds hU (Iio_mem_nhds hrs)
          obtain ⟨⟨v, a⟩, ⟨hvU, has⟩, hFva⟩ := mem_closure_iff_nhds.mp hmem _ hprod
          exact ⟨v, hvU, hFva.trans (EReal.coe_le_coe_iff.mpr has.le)⟩
        have hle : Filter.liminf F (𝓝 u) ≤ (s : EReal) :=
          Filter.liminf_le_of_frequently_le hfreq (by isBoundedDefault)
        exact not_le.mpr hc2 hle

end AnalysisBase.Convex
