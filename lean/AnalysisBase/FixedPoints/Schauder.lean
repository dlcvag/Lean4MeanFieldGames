/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Schauder's Fixed Point Theorem

This module proves the Schauder projection lemma and Schauder's fixed-point theorem from Evans,
*Partial Differential Equations* (2nd ed., 2010), Section 9.2.2, Theorem 3 (printed p. 538):

* `AnalysisBase.FixedPoints.schauder_projection` (`Schauder-Projection`): any nonempty compact
  subset `K` of a real normed space admits, for every `ε > 0`, a continuous map `P` on `K` into
  the convex hull of a nonempty finite subset `s ⊆ K` satisfying `‖P u - u‖ < ε` on `K`.
* `AnalysisBase.FixedPoints.schauder_fixed_point` (`Schauder-Fixed-Point`): any continuous self-map
  of a nonempty compact convex subset `K` of a real normed space has a fixed point in `K`.

Finite-dimensional fixed points on standard simplices are obtained internally via Kuhn's cubical
Sperner lemma and Brouwer's theorem on `[0, 1]^n`, keeping the file self-contained in Mathlib.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Metric Topology

namespace AnalysisBase.FixedPoints

/-! ### Private combinatorial and finite-dimensional helpers (Kuhn–Sperner and Brouwer) -/

private lemma sum_mod_two_eq_card_filter {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) % 2 = (s.filter (fun x => f x % 2 = 1)).card % 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [ha])]
      omega
    · omega

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.filter_insert, Finset.filter_insert, Finset.card_insert_of_notMem ha]
    split_ifs <;> rw [Finset.card_insert_of_notMem (by simp [ha])] <;> omega

private lemma card_mod_two_eq_zero_of_involution {α : Type*} (s : Finset α)
    (g : α → α) (hg_mem : ∀ x ∈ s, g x ∈ s) (hg_inv : ∀ x ∈ s, g (g x) = x)
    (hg_ne : ∀ x ∈ s, g x ≠ x) :
    s.card % 2 = 0 := by
  classical
  suffices ∀ n : ℕ, ∀ t : Finset α, t.card = n →
      (∀ x ∈ t, g x ∈ t) → (∀ x ∈ t, g (g x) = x) → (∀ x ∈ t, g x ≠ x) → t.card % 2 = 0 from
    this s.card s rfl hg_mem hg_inv hg_ne
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t hcard ht_mem ht_inv ht_ne
    rcases t.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · let b := g a
      have hb_er : b ∈ t.erase a := Finset.mem_erase.mpr ⟨ht_ne a ha, ht_mem a ha⟩
      let t' := (t.erase a).erase b
      have hcard_er : (t.erase a).card + 1 = t.card := Finset.card_erase_add_one ha
      have hcard_t' : t'.card + 1 = (t.erase a).card := Finset.card_erase_add_one hb_er
      have ht'_mem : ∀ x ∈ t', g x ∈ t' := by
        intro x hx
        have hx_er : x ∈ t.erase a := Finset.mem_of_mem_erase hx
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp hx_er).1
        have hxt : x ∈ t := Finset.mem_of_mem_erase hx_er
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ht_mem x hxt⟩⟩
        · intro hgx_b
          exact hxa ((ht_inv x hxt).symm.trans ((congrArg g hgx_b).trans (ht_inv a ha)))
        · intro hgx_a
          exact hxb ((ht_inv x hxt).symm.trans (congrArg g hgx_a))
      have ht'_mod : t'.card % 2 = 0 := ih t'.card (by omega) t' rfl ht'_mem
        (fun x hx => ht_inv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        (fun x hx => ht_ne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      omega

private def isDoorAt {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) (k : Fin (n + 1)) : Prop :=
  ∀ j : Fin n, ∃ l : Fin (n + 1), l ≠ k ∧ f l = j.castSucc

private lemma image_erase_of_isDoorAt {n : ℕ} {f : Fin (n + 1) → Fin (n + 1)} {k : Fin (n + 1)}
    (hk : isDoorAt f k) :
    Finset.image f (Finset.univ.erase k) = Finset.image Fin.castSucc Finset.univ ∧
      Set.InjOn f (Finset.univ.erase k : Set (Fin (n + 1))) := by
  have hsub : Finset.image Fin.castSucc (Finset.univ : Finset (Fin n)) ⊆
      Finset.image f (Finset.univ.erase k) := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l, hlk, hfl⟩ := hk j
    exact Finset.mem_image.mpr ⟨l, Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩, hfl⟩
  have hcard_cast : (Finset.image Fin.castSucc (Finset.univ : Finset (Fin n))).card = n := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n), Finset.card_fin]
  have hcard_erase : (Finset.univ.erase k).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    omega
  have heq : Finset.image f (Finset.univ.erase k) = Finset.image Fin.castSucc Finset.univ :=
    (Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_le.trans_eq (hcard_erase.trans hcard_cast.symm))).symm
  refine ⟨heq, Finset.injOn_of_card_image_eq ?_⟩
  rw [heq, hcard_cast, hcard_erase]

private lemma card_doors_mod_two {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    [DecidablePred (isDoorAt f)] [Decidable (Function.Surjective f)] :
    ((Finset.univ : Finset (Fin (n + 1))).filter (isDoorAt f)).card % 2 =
      if Function.Surjective f then 1 else 0 := by
  split_ifs with hsurj
  · obtain ⟨k₀, hk₀⟩ := hsurj (Fin.last n)
    have hfilter : (Finset.univ : Finset (Fin (n + 1))).filter (isDoorAt f) = {k₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hk
        by_contra hne
        have hmem : Fin.last n ∈ Finset.image f (Finset.univ.erase k) :=
          Finset.mem_image.mpr ⟨k₀, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ k₀⟩, hk₀⟩
        rw [(image_erase_of_isDoorAt hk).1] at hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        exact Fin.castSucc_ne_last j hj
      · rintro rfl j
        obtain ⟨l, hl⟩ := hsurj j.castSucc
        exact ⟨l, fun h => Fin.castSucc_ne_last j (hl.symm.trans (h ▸ hk₀)), hl⟩
    rw [hfilter, Finset.card_singleton]
  · set D := (Finset.univ : Finset (Fin (n + 1))).filter (isDoorAt f)
    rcases D.eq_empty_or_nonempty with hD | ⟨k₁, hk₁_mem⟩
    · rw [hD, Finset.card_empty]
    · have hk₁ : isDoorAt f k₁ := (Finset.mem_filter.mp hk₁_mem).2
      have hfk₁_ne : f k₁ ≠ Fin.last n := by
        intro hlast
        refine hsurj (fun y => ?_)
        rcases Fin.eq_castSucc_or_eq_last y with ⟨j, rfl⟩ | rfl
        · obtain ⟨l, _, hl⟩ := hk₁ j
          exact ⟨l, hl⟩
        · exact ⟨k₁, hlast⟩
      let j₀ : Fin n := ⟨(f k₁).val,
        lt_of_le_of_ne (Fin.le_last _) (fun h => hfk₁_ne (Fin.ext h))⟩
      have hj₀_eq : j₀.castSucc = f k₁ := Fin.ext rfl
      obtain ⟨k₂, hk₂_ne, hk₂_eq⟩ := hk₁ j₀
      have hD_eq : D = {k₁, k₂} := by
        ext k
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hnot
          push Not at hnot
          have hinj := (image_erase_of_isDoorAt hk).2
          exact hk₂_ne (hinj (Finset.mem_erase.mpr ⟨Ne.symm hnot.2, Finset.mem_univ k₂⟩)
            (Finset.mem_erase.mpr ⟨Ne.symm hnot.1, Finset.mem_univ k₁⟩)
            (hk₂_eq.trans hj₀_eq))
        · rintro (rfl | rfl)
          · exact hk₁
          · intro j
            by_cases hjj : j = j₀
            · exact ⟨k₁, Ne.symm hk₂_ne, hjj ▸ hj₀_eq.symm⟩
            · obtain ⟨l, _, hfl⟩ := hk₁ j
              exact ⟨l, fun h => hjj (Fin.castSucc_injective n (hfl.symm.trans (h ▸ hk₂_eq))), hfl⟩
      rw [hD_eq, Finset.card_pair hk₂_ne.symm]

private abbrev KuhnSimplex (n M : ℕ) : Type :=
  (Fin n → Fin (M + 1)) × Equiv.Perm (Fin n)

private def kuhnVertex {n M : ℕ} (s : KuhnSimplex n M) (k : Fin (n + 1)) (i : Fin n) :
    Fin (M + 2) :=
  if (s.2.symm i).val < k.val then (s.1 i).succ else (s.1 i).castSucc

private def isRainbow {n M : ℕ} (c : (Fin n → Fin (M + 2)) → Fin (n + 1))
    (s : KuhnSimplex n M) : Prop :=
  Function.Surjective (fun k : Fin (n + 1) => c (kuhnVertex s k))

private def isDoor {n M : ℕ} (c : (Fin n → Fin (M + 2)) → Fin (n + 1)) :
    KuhnSimplex n M × Fin (n + 1) → Prop
  | (s, k) => ∀ j : Fin n, ∃ l : Fin (n + 1), l ≠ k ∧ c (kuhnVertex s l) = j.castSucc

private def liftPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun i => (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun i => (τ.symm i).castSucc)
  left_inv x := Fin.lastCases (by simp) (fun i => by simp) x
  right_inv x := Fin.lastCases (by simp) (fun i => by simp) x

private def dropPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ (Fin.last m) = Fin.last m) :
    Equiv.Perm (Fin m) where
  toFun i := ⟨(σ i.castSucc).val, lt_of_le_of_ne (Fin.le_last _) (fun h =>
    Fin.castSucc_ne_last i (σ.injective ((Fin.ext h).trans hσ.symm)))⟩
  invFun i := ⟨(σ.symm i.castSucc).val, lt_of_le_of_ne (Fin.le_last _) (fun h => by
    have hsymm : σ.symm (Fin.last m) = Fin.last m := σ.symm_apply_eq.mpr hσ.symm
    exact Fin.castSucc_ne_last i (σ.symm.injective ((Fin.ext h).trans hsymm.symm)))⟩
  left_inv i := by
    have hlt : (σ i.castSucc).val < m := lt_of_le_of_ne (Fin.le_last _) (fun h =>
      Fin.castSucc_ne_last i (σ.injective ((Fin.ext h).trans hσ.symm)))
    have hcast : (⟨(σ i.castSucc).val, hlt⟩ : Fin m).castSucc = σ i.castSucc := Fin.ext rfl
    ext; change (σ.symm (⟨(σ i.castSucc).val, hlt⟩ : Fin m).castSucc).val = i.val
    rw [hcast, σ.symm_apply_apply]; rfl
  right_inv i := by
    have hsymm : σ.symm (Fin.last m) = Fin.last m := σ.symm_apply_eq.mpr hσ.symm
    have hlt : (σ.symm i.castSucc).val < m := lt_of_le_of_ne (Fin.le_last _) (fun h =>
      Fin.castSucc_ne_last i (σ.symm.injective ((Fin.ext h).trans hsymm.symm)))
    have hcast : (⟨(σ.symm i.castSucc).val, hlt⟩ : Fin m).castSucc = σ.symm i.castSucc :=
      Fin.ext rfl
    ext; change (σ (⟨(σ.symm i.castSucc).val, hlt⟩ : Fin m).castSucc).val = i.val
    rw [hcast, σ.apply_symm_apply]; rfl

private lemma liftPerm_dropPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hσ : σ (Fin.last m) = Fin.last m) : liftPerm (dropPerm σ hσ) = σ := by
  ext x
  exact Fin.lastCases (by simp [liftPerm, hσ]) (fun i => by simp [liftPerm, dropPerm]) x

private lemma dropPerm_liftPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    dropPerm (liftPerm τ) (by simp [liftPerm]) = τ := by ext i; simp [dropPerm, liftPerm]

private lemma kuhnVertex_snoc_liftPerm {m M : ℕ} (s₀ : KuhnSimplex m M) (r : Fin (m + 1)) :
    kuhnVertex ((Fin.snoc s₀.1 0 : Fin (m + 1) → Fin (M + 1)), liftPerm s₀.2) r.castSucc =
      Fin.snoc (kuhnVertex s₀ r) 0 := by
  funext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · have hsymm : (liftPerm s₀.2).symm (Fin.last m) = Fin.last m := by simp [liftPerm]
    have hnot : ¬ ((liftPerm s₀.2).symm (Fin.last m)).val < r.castSucc.val := by
      rw [hsymm]; exact not_lt_of_ge (Fin.le_last r)
    dsimp only [kuhnVertex]
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h))]; simp
  · have hsymm : (liftPerm s₀.2).symm i.castSucc = (s₀.2.symm i).castSucc := by simp [liftPerm]
    simp [kuhnVertex, hsymm]

private lemma kuhnVertex_swap_mid {m M : ℕ} (b : Fin (m + 1) → Fin (M + 1))
    (σ : Equiv.Perm (Fin (m + 1))) {k : Fin (m + 2)} (hk0 : 0 < k.val) (hkm : k.val < m + 1)
    {l : Fin (m + 2)} (hlk : l ≠ k) :
    kuhnVertex (b, σ * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, hkm⟩) l =
      kuhnVertex (b, σ) l := by
  let p : Fin (m + 1) := ⟨k.val - 1, by omega⟩
  let q : Fin (m + 1) := ⟨k.val, hkm⟩
  funext i
  have hsymm : (σ * Equiv.swap p q).symm i = Equiv.swap p q (σ.symm i) := rfl
  have hl_ne_val : l.val ≠ k.val := fun h => hlk (Fin.ext h)
  have hiff : (Equiv.swap p q (σ.symm i)).val < l.val ↔ (σ.symm i).val < l.val := by
    by_cases h1 : σ.symm i = p
    · rw [h1, Equiv.swap_apply_left]; change k.val < l.val ↔ k.val - 1 < l.val; omega
    · by_cases h2 : σ.symm i = q
      · rw [h2, Equiv.swap_apply_right]; change k.val - 1 < l.val ↔ k.val < l.val; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  dsimp only [kuhnVertex]
  change (if ((σ * Equiv.swap p q).symm i).val < l.val then (b i).succ else (b i).castSucc) = _
  rw [hsymm]
  exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

private def shiftUpBase {m M : ℕ} (b : Fin (m + 1) → Fin (M + 1)) (i₀ i : Fin (m + 1)) :
    Fin (M + 1) := if i = i₀ then ⟨min ((b i).val + 1) M, by omega⟩ else b i

private def shiftDownBase {m M : ℕ} (b : Fin (m + 1) → Fin (M + 1)) (i₀ i : Fin (m + 1)) :
    Fin (M + 1) := if i = i₀ then ⟨(b i).val - 1, by have := (b i).isLt; omega⟩ else b i

private lemma shiftDownBase_shiftUpBase {m M : ℕ} (b : Fin (m + 1) → Fin (M + 1))
    {i₀ : Fin (m + 1)} (hb : (b i₀).val < M) : shiftDownBase (shiftUpBase b i₀) i₀ = b := by
  funext i
  by_cases hi : i = i₀
  · subst hi; ext; simp only [shiftDownBase, shiftUpBase, ite_true]; omega
  · simp [shiftDownBase, shiftUpBase, hi]

private lemma shiftUpBase_shiftDownBase {m M : ℕ} (b : Fin (m + 1) → Fin (M + 1))
    {i₀ : Fin (m + 1)} (hb : 0 < (b i₀).val) : shiftUpBase (shiftDownBase b i₀) i₀ = b := by
  funext i
  by_cases hi : i = i₀
  · subst hi; have := (b i).isLt; ext; simp only [shiftUpBase, shiftDownBase, ite_true]; omega
  · simp [shiftUpBase, shiftDownBase, hi]

private lemma kuhnVertex_shift_up {m M : ℕ} (b : Fin (m + 1) → Fin (M + 1))
    (σ : Equiv.Perm (Fin (m + 1))) (hb : (b (σ 0)).val < M) (r : Fin (m + 1)) :
    kuhnVertex (shiftUpBase b (σ 0), σ * finRotate (m + 1)) r.castSucc =
      kuhnVertex (b, σ) r.succ := by
  funext i
  have hsymm : (σ * finRotate (m + 1)).symm i = (finRotate (m + 1)).symm (σ.symm i) := rfl
  by_cases hi : i = σ 0
  · subst hi
    have hrot0 : (finRotate (m + 1)).symm 0 = Fin.last m :=
      (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
    have hnot : ¬ ((σ * finRotate (m + 1)).symm (σ 0)).val < r.castSucc.val := by
      rw [hsymm, σ.symm_apply_apply, hrot0]; exact not_lt_of_ge (Fin.le_last r)
    have hpos : (σ.symm (σ 0)).val < r.succ.val := by
      rw [σ.symm_apply_apply]; exact Nat.succ_pos _
    dsimp only [kuhnVertex]
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h)),
      ite_eq_left_iff.mpr (fun h => False.elim (h hpos))]
    ext; simp only [shiftUpBase, ite_true, Fin.val_castSucc, Fin.val_succ]; omega
  · have hu_ne : σ.symm i ≠ 0 := fun h => hi (by simpa using congrArg σ h)
    have hu_pos : 0 < (σ.symm i).val := Nat.pos_of_ne_zero (fun h => hu_ne (Fin.ext h))
    let u_pred : Fin (m + 1) := ⟨(σ.symm i).val - 1, by omega⟩
    have hu_lt : u_pred.val < m := by
      have := (σ.symm i).isLt; change (σ.symm i).val - 1 < m; omega
    have hrot_u : (finRotate (m + 1)).symm (σ.symm i) = u_pred := by
      apply (finRotate (m + 1)).injective
      rw [Equiv.apply_symm_apply, finRotate_of_lt hu_lt]
      ext; change (σ.symm i).val = (σ.symm i).val - 1 + 1; omega
    have hiff : u_pred.val < r.castSucc.val ↔ (σ.symm i).val < r.succ.val := by
      change (σ.symm i).val - 1 < r.val ↔ (σ.symm i).val < r.val + 1; omega
    dsimp only [kuhnVertex]; rw [hsymm, hrot_u]
    simp only [shiftUpBase, hi, ite_false]
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

private lemma kuhn_sperner_parity (n M : ℕ) :
    ∀ (c : (Fin n → Fin (M + 2)) → Fin (n + 1)) [DecidablePred (isRainbow c)],
      (∀ v i, v i = 0 → (c v).val ≤ i.val) →
      (∀ v i, v i = Fin.last (M + 1) → c v ≠ i.castSucc) →
      ((Finset.univ : Finset (KuhnSimplex n M)).filter (isRainbow c)).card % 2 = 1 := by
  induction n with
  | zero =>
    intro c _ _ _
    let s₀ : KuhnSimplex 0 M := (Fin.elim0, Equiv.refl _)
    have hsurj : isRainbow c s₀ := fun y =>
      ⟨0, (Fin.eq_zero (c (kuhnVertex s₀ 0))).trans (Fin.eq_zero y).symm⟩
    have hfilt : (Finset.univ : Finset (KuhnSimplex 0 M)).filter (isRainbow c) = {s₀} := by
      ext s
      have hs : s = s₀ := Subsingleton.elim s s₀
      subst hs
      simp [hsurj]
    rw [hfilt, Finset.card_singleton]
  | succ m ih =>
    intro c _ h_zero h_top
    classical
    let Doors : Finset (KuhnSimplex (m + 1) M × Fin (m + 2)) :=
      Finset.univ.filter (isDoor c)
    have h_doors_mod :
        Doors.card % 2 =
          ((Finset.univ : Finset (KuhnSimplex (m + 1) M)).filter (isRainbow c)).card % 2 := by
      have hcard_prod : Doors.card = ∑ s : KuhnSimplex (m + 1) M,
          ((Finset.univ : Finset (Fin (m + 2))).filter (fun k => isDoor c (s, k))).card := by
        simp only [Doors, Finset.card_filter]
        exact Fintype.sum_prod_type _
      rw [hcard_prod, sum_mod_two_eq_card_filter]
      congr 2
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfilt_eq :
          (Finset.univ : Finset (Fin (m + 2))).filter (fun k => isDoor c (s, k)) =
            (Finset.univ : Finset (Fin (m + 2))).filter
              (isDoorAt (fun k => c (kuhnVertex s k))) := by
        ext k
        rfl
      rw [hfilt_eq, card_doors_mod_two (fun k => c (kuhnVertex s k))]
      unfold isRainbow
      split_ifs with hs <;> simp [hs]
    let isBdry : KuhnSimplex (m + 1) M × Fin (m + 2) → Prop := fun sk =>
      sk.2 = Fin.last (m + 1) ∧ sk.1.2 (Fin.last m) = Fin.last m ∧ sk.1.1 (Fin.last m) = 0
    let BdryDoors := Doors.filter isBdry
    let IntDoors := Doors.filter (fun sk => ¬ isBdry sk)
    have h_split : Doors.card = BdryDoors.card + IntDoors.card :=
      (card_filter_add_card_filter_not Doors isBdry).symm
    let c' : (Fin m → Fin (M + 2)) → Fin (m + 1) := fun v =>
      ⟨(c (Fin.snoc v 0)).val, Nat.lt_succ_of_le
        (h_zero (Fin.snoc v 0) (Fin.last m)
          (by simp : (Fin.snoc v 0 : Fin (m + 1) → Fin (M + 2)) (Fin.last m) = 0))⟩
    have hc'_zero : ∀ v i, v i = 0 → (c' v).val ≤ i.val := by
      intro v i hvi
      exact h_zero (Fin.snoc v 0) i.castSucc (by simpa using hvi)
    have hc'_top : ∀ v i, v i = Fin.last (M + 1) → c' v ≠ i.castSucc := by
      intro v i hvi hcontra
      have hval : (c (Fin.snoc v 0)).val = i.val := congrArg Fin.val hcontra
      exact h_top (Fin.snoc v 0) i.castSucc (by simpa using hvi) (Fin.ext hval)
    have h_bdry_card :
        BdryDoors.card = ((Finset.univ : Finset (KuhnSimplex m M)).filter (isRainbow c')).card := by
      symm
      refine Finset.card_bij
        (fun (s₀ : KuhnSimplex m M) _ =>
          (((Fin.snoc s₀.1 0 : Fin (m + 1) → Fin (M + 1)), liftPerm s₀.2), Fin.last (m + 1)))
        ?_ ?_ ?_
      · intro s₀ hs₀
        have hs₀_rain : isRainbow c' s₀ := (Finset.mem_filter.mp hs₀).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          rfl, by simp [liftPerm], by simp⟩
        intro j
        obtain ⟨r, hr⟩ := hs₀_rain j
        refine ⟨r.castSucc, Fin.castSucc_ne_last r, ?_⟩
        rw [kuhnVertex_snoc_liftPerm]
        exact Fin.ext (by simpa [c'] using congrArg Fin.val hr)
      · intro s₁ _ s₂ _ heq
        have hpair :
            ((Fin.snoc s₁.1 0 : Fin (m + 1) → Fin (M + 1)), liftPerm s₁.2) =
              ((Fin.snoc s₂.1 0 : Fin (m + 1) → Fin (M + 1)), liftPerm s₂.2) :=
          (Prod.mk.inj heq).1
        have h1 : s₁.1 = s₂.1 := funext (fun i => by
          simpa using congrFun (Prod.mk.inj hpair).1 i.castSucc)
        have h2 : s₁.2 = s₂.2 := by
          have hperm : dropPerm (liftPerm s₁.2) (by simp [liftPerm]) =
              dropPerm (liftPerm s₂.2) (by simp [liftPerm]) := by
            simp [(Prod.mk.inj hpair).2]
          rwa [dropPerm_liftPerm, dropPerm_liftPerm] at hperm
        exact Prod.ext h1 h2
      · rintro ⟨⟨b, σ⟩, k⟩ hsk
        obtain ⟨hdoor_mem, hk_last, hσ_last, hb_last⟩ := Finset.mem_filter.mp hsk
        have hdoor : isDoor c ((b, σ), k) := (Finset.mem_filter.mp hdoor_mem).2
        subst hk_last
        let s₀ : KuhnSimplex m M := (Fin.init b, dropPerm σ hσ_last)
        have hb_eq : Fin.snoc s₀.1 0 = b := by rw [← hb_last]; exact Fin.snoc_init_self b
        have hσ_eq : liftPerm s₀.2 = σ := liftPerm_dropPerm σ hσ_last
        refine ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, ?_⟩, by simp [hb_eq, hσ_eq]⟩
        intro j
        obtain ⟨l, hlk, hcl⟩ := hdoor j
        let r : Fin (m + 1) := ⟨l.val, lt_of_le_of_ne (Fin.le_last l) (fun h => hlk (Fin.ext h))⟩
        have hr_cast : r.castSucc = l := Fin.ext rfl
        have hv_eq : kuhnVertex (b, σ) l = Fin.snoc (kuhnVertex s₀ r) 0 := by
          rw [← hb_eq, ← hσ_eq, ← hr_cast, kuhnVertex_snoc_liftPerm]
        refine ⟨r, Fin.ext ?_⟩
        change (c (Fin.snoc (kuhnVertex s₀ r) 0)).val = j.val
        rw [← hv_eq, hcl]
        rfl
    have h_bdry_mod : BdryDoors.card % 2 = 1 := by
      rw [h_bdry_card]
      exact ih c' hc'_zero hc'_top
    have h_no_top_zero : ∀ b σ, isDoor c ((b, σ), 0) → (b (σ 0)).val < M := by
      intro b σ hd
      by_contra hge
      have heqM : (b (σ 0)).val = M := by have := (b (σ 0)).isLt; omega
      obtain ⟨l, hl0, hcl⟩ := hd (σ 0)
      have hl_pos : 0 < l.val := Nat.pos_of_ne_zero (fun h => hl0 (Fin.ext h))
      have hpos_symm : (σ.symm (σ 0)).val < l.val := by simp [hl_pos]
      have hv_top : kuhnVertex (b, σ) l (σ 0) = Fin.last (M + 1) := by
        dsimp only [kuhnVertex]
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h hpos_symm))]
        ext
        simp [heqM]
      exact h_top _ (σ 0) hv_top hcl
    have h_no_bot_last : ∀ b σ, ((b, σ), Fin.last (m + 1)) ∈ IntDoors →
        0 < (b (σ (Fin.last m))).val := by
      intro b σ hmem
      obtain ⟨hd_mem, hnot_bdry⟩ := Finset.mem_filter.mp hmem
      have hd : isDoor c ((b, σ), Fin.last (m + 1)) := (Finset.mem_filter.mp hd_mem).2
      by_contra hle
      have h0_val : (b (σ (Fin.last m))).val = 0 := Nat.eq_zero_of_not_pos hle
      have hb0 : b (σ (Fin.last m)) = 0 := Fin.ext (by simp [h0_val])
      have hσ_ne : σ (Fin.last m) ≠ Fin.last m := fun hσ =>
        hnot_bdry ⟨rfl, hσ, by simpa [hσ] using hb0⟩
      have hσ_lt : (σ (Fin.last m)).val < m :=
        lt_of_le_of_ne (Fin.le_last _) (fun h => hσ_ne (Fin.ext h))
      obtain ⟨l, hllast, hcl⟩ := hd (Fin.last m)
      have hl_le : l.val ≤ m := by
        have := l.isLt
        have : l.val ≠ m + 1 := fun h => hllast (Fin.ext h)
        omega
      have hnot_lt : ¬ (σ.symm (σ (Fin.last m))).val < l.val := by
        rw [σ.symm_apply_apply]
        exact not_lt_of_ge hl_le
      have hv0 : kuhnVertex (b, σ) l (σ (Fin.last m)) = 0 := by
        dsimp only [kuhnVertex]
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot_lt h))]
        simp [hb0]
      have hval_le := h_zero _ (σ (Fin.last m)) hv0
      rw [hcl] at hval_le
      change m ≤ (σ (Fin.last m)).val at hval_le
      omega
    have hrot_symm0 : (finRotate (m + 1)).symm 0 = Fin.last m :=
      (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
    have hlast_ne0 : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.last_pos.ne'
    have hk_mid : ∀ {k : Fin (m + 2)}, k ≠ 0 → k ≠ Fin.last (m + 1) →
        0 < k.val ∧ k.val < m + 1 := fun {k} hk0 hkl =>
      ⟨Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h)), by
        have := k.isLt; have : k.val ≠ m + 1 := fun h => hkl (Fin.ext h); omega⟩
    let pairDoor : KuhnSimplex (m + 1) M × Fin (m + 2) → KuhnSimplex (m + 1) M × Fin (m + 2) :=
      fun ⟨⟨b, σ⟩, k⟩ =>
        if hk0 : k = 0 then
          ((shiftUpBase b (σ 0), σ * finRotate (m + 1)), Fin.last (m + 1))
        else if hkl : k = Fin.last (m + 1) then
          ((shiftDownBase b (σ (Fin.last m)), σ * (finRotate (m + 1)).symm), 0)
        else
          ((b, σ * Equiv.swap ⟨k.val - 1, by have := hk_mid hk0 hkl; omega⟩
            ⟨k.val, (hk_mid hk0 hkl).2⟩), k)
    have h_int_mod : IntDoors.card % 2 = 0 := by
      refine card_mod_two_eq_zero_of_involution IntDoors pairDoor ?_ ?_ ?_
      · rintro ⟨⟨b, σ⟩, k⟩ hmem
        obtain ⟨hd_mem, _⟩ := Finset.mem_filter.mp hmem
        have hd : isDoor c ((b, σ), k) := (Finset.mem_filter.mp hd_mem).2
        by_cases hk0 : k = 0
        · subst hk0
          have hb : (b (σ 0)).val < M := h_no_top_zero b σ hd
          simp only [pairDoor, dite_true]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro j
            obtain ⟨l, hl0, hcl⟩ := hd j
            have hl_pos : 0 < l.val := Nat.pos_of_ne_zero (fun h => hl0 (Fin.ext h))
            let r : Fin (m + 1) := ⟨l.val - 1, by have := l.isLt; omega⟩
            have hr_succ : r.succ = l := Fin.ext (by change l.val - 1 + 1 = l.val; omega)
            refine ⟨r.castSucc, Fin.castSucc_ne_last r, ?_⟩
            rw [kuhnVertex_shift_up b σ hb r, hr_succ]; exact hcl
          · rintro ⟨_, hσ', hb'0⟩
            dsimp only at hσ' hb'0
            have hrot_last : (σ * finRotate (m + 1)) (Fin.last m) = σ 0 := by
              change σ (finRotate (m + 1) (Fin.last m)) = σ 0; rw [finRotate_last]
            have hσ0_last : σ 0 = Fin.last m := hrot_last.symm.trans hσ'
            have hval0 : (shiftUpBase b (σ 0) (Fin.last m)).val = 0 := by rw [hb'0]; rfl
            simp only [shiftUpBase, hσ0_last, ite_true] at hval0; omega
        · by_cases hkl : k = Fin.last (m + 1)
          · subst hkl
            have hb : 0 < (b (σ (Fin.last m))).val := h_no_bot_last b σ hmem
            simp only [pairDoor, hlast_ne0, dite_false, dite_true]
            let b' := shiftDownBase b (σ (Fin.last m))
            let σ' := σ * (finRotate (m + 1)).symm
            have hσ'0 : σ' 0 = σ (Fin.last m) := by
              change σ ((finRotate (m + 1)).symm 0) = σ (Fin.last m); rw [hrot_symm0]
            have hb'_lt : (b' (σ' 0)).val < M := by
              rw [hσ'0]; simp only [b', shiftDownBase, ite_true]
              have := (b (σ (Fin.last m))).isLt; omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              fun h => hlast_ne0 h.1.symm⟩
            intro j
            obtain ⟨l, hll, hcl⟩ := hd j
            let r : Fin (m + 1) :=
              ⟨l.val, lt_of_le_of_ne (Fin.le_last l) (fun h => hll (Fin.ext h))⟩
            have hr_cast : r.castSucc = l := Fin.ext rfl
            have hshift := kuhnVertex_shift_up b' σ' hb'_lt r
            have hb_up : shiftUpBase b' (σ' 0) = b := hσ'0 ▸ shiftUpBase_shiftDownBase b hb
            have hσ_up : σ' * finRotate (m + 1) = σ := by ext x; simp [σ']
            rw [hb_up, hσ_up, hr_cast] at hshift
            exact ⟨r.succ, Fin.succ_ne_zero r, hshift.symm ▸ hcl⟩
          · obtain ⟨hk_pos, hk_lt⟩ := hk_mid hk0 hkl
            simp only [pairDoor, hk0, hkl, dite_false]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              fun h => hkl h.1⟩
            intro j
            obtain ⟨l, hlk, hcl⟩ := hd j
            exact ⟨l, hlk, (kuhnVertex_swap_mid b σ hk_pos hk_lt hlk).symm ▸ hcl⟩
      · rintro ⟨⟨b, σ⟩, k⟩ hmem
        obtain ⟨hd_mem, _⟩ := Finset.mem_filter.mp hmem
        have hd : isDoor c ((b, σ), k) := (Finset.mem_filter.mp hd_mem).2
        by_cases hk0 : k = 0
        · subst hk0
          have hb : (b (σ 0)).val < M := h_no_top_zero b σ hd
          have hσ'_last : (σ * finRotate (m + 1)) (Fin.last m) = σ 0 := by
            change σ (finRotate (m + 1) (Fin.last m)) = σ 0; rw [finRotate_last]
          simp only [pairDoor, dite_true, hlast_ne0, dite_false, hσ'_last,
            shiftDownBase_shiftUpBase b hb]
          exact Prod.ext (Prod.ext rfl (by ext x; simp)) rfl
        · by_cases hkl : k = Fin.last (m + 1)
          · subst hkl
            have hb : 0 < (b (σ (Fin.last m))).val := h_no_bot_last b σ hmem
            have hσ'0 : (σ * (finRotate (m + 1)).symm) 0 = σ (Fin.last m) := by
              change σ ((finRotate (m + 1)).symm 0) = σ (Fin.last m); rw [hrot_symm0]
            simp only [pairDoor, hlast_ne0, dite_false, dite_true, hσ'0,
              shiftUpBase_shiftDownBase b hb]
            exact Prod.ext (Prod.ext rfl (by ext x; simp)) rfl
          · simp only [pairDoor, hk0, hkl, dite_false]
            exact Prod.ext (Prod.ext rfl (by ext x; simp [mul_assoc])) rfl
      · rintro ⟨⟨b, σ⟩, k⟩ _
        by_cases hk0 : k = 0
        · subst hk0; simp only [pairDoor, dite_true]
          exact fun heq => hlast_ne0 (congrArg Prod.snd heq)
        · by_cases hkl : k = Fin.last (m + 1)
          · subst hkl; simp only [pairDoor, hlast_ne0, dite_false, dite_true]
            exact fun heq => hlast_ne0.symm (congrArg Prod.snd heq)
          · obtain ⟨hk_pos, hk_lt⟩ := hk_mid hk0 hkl
            simp only [pairDoor, hk0, hkl, dite_false]
            intro heq
            have hperm : σ * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, hk_lt⟩ = σ :=
              congrArg Prod.snd (congrArg Prod.fst heq)
            have hswap : Equiv.swap (⟨k.val - 1, by omega⟩ : Fin (m + 1)) ⟨k.val, hk_lt⟩ = 1 :=
              mul_left_cancel (hperm.trans (mul_one σ).symm)
            have hpq := congrArg (fun τ : Equiv.Perm (Fin (m + 1)) =>
              (τ ⟨k.val - 1, by omega⟩).val) hswap
            simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at hpq
            change k.val = k.val - 1 at hpq; omega
    omega

private def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

private noncomputable def gridPt {n : ℕ} (M : ℕ) (v : Fin n → Fin (M + 2)) : Fin n → ℝ :=
  fun i => (v i : ℝ) / ((M : ℝ) + 1)

private lemma gridPt_mem_unitCube {n : ℕ} (M : ℕ) (v : Fin n → Fin (M + 2)) :
    gridPt M v ∈ unitCube n := by
  intro i
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hv_le : ((v i : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
    exact_mod_cast Nat.le_of_lt_succ (v i).isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr hv_le⟩

private lemma norm_gridPt_kuhnVertex_sub_le {n M : ℕ} (s : KuhnSimplex n M) (k : Fin (n + 1)) :
    ‖gridPt M (kuhnVertex s k) - gridPt M (kuhnVertex s 0)‖ ≤ 1 / ((M : ℝ) + 1) := by
  have hpos : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
  rw [pi_norm_le_iff_of_nonneg hpos]
  intro i
  have hv0 : kuhnVertex s 0 i = (s.1 i).castSucc := by simp [kuhnVertex]
  simp only [Pi.sub_apply, gridPt, hv0, Real.norm_eq_abs]
  dsimp only [kuhnVertex]
  split_ifs with hlt
  · simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    have hdiff : (((s.1 i : ℕ) : ℝ) + 1) / ((M : ℝ) + 1) -
        ((s.1 i : ℕ) : ℝ) / ((M : ℝ) + 1) = 1 / ((M : ℝ) + 1) := by ring
    rw [hdiff, abs_of_nonneg hpos]
  · simp only [sub_self, abs_zero]
    exact hpos

private noncomputable def brouwerColor {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (M : ℕ)
    (v : Fin n → Fin (M + 2)) : Fin (n + 1) :=
  open scoped Classical in
  let P : Fin n → Prop := fun i => v i = 0 ∨ gridPt M v i < f (gridPt M v) i
  if h : ∃ i : Fin n, P i then (Fin.find P h).castSucc else Fin.last n

private lemma brouwerColor_eq_last_imp {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {M : ℕ}
    {v : Fin n → Fin (M + 2)} (hc : brouwerColor f M v = Fin.last n) (i : Fin n) :
    f (gridPt M v) i ≤ gridPt M v i := by
  classical
  dsimp only [brouwerColor] at hc
  split_ifs at hc with hex
  · exact False.elim (Fin.castSucc_ne_last _ hc)
  · push Not at hex
    exact (hex i).2

private lemma brouwerColor_eq_castSucc_imp {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_maps : Set.MapsTo f (unitCube n) (unitCube n)) {M : ℕ}
    {v : Fin n → Fin (M + 2)} {i : Fin n} (hc : brouwerColor f M v = i.castSucc) :
    gridPt M v i ≤ f (gridPt M v) i := by
  classical
  dsimp only [brouwerColor] at hc
  split_ifs at hc with hex
  · have hfind : Fin.find _ hex = i := Fin.castSucc_injective n hc
    rcases hfind ▸ Fin.find_spec hex with hv0 | hlt
    · simp only [gridPt, hv0, Fin.val_zero, Nat.cast_zero, zero_div]
      exact (hf_maps (gridPt_mem_unitCube _ _) i).1
    · exact hlt.le
  · exact False.elim (Fin.castSucc_ne_last i hc.symm)

private lemma brouwer_unitCube {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_cont : ContinuousOn f (unitCube n)) (hf_maps : Set.MapsTo f (unitCube n) (unitCube n)) :
    ∃ x ∈ unitCube n, f x = x := by
  classical
  have hex_rainbow : ∀ M : ℕ, ∃ s : KuhnSimplex n M, isRainbow (brouwerColor f M) s := by
    intro M
    have hc_zero : ∀ v i, v i = 0 → (brouwerColor f M v).val ≤ i.val := by
      intro v i hvi
      dsimp only [brouwerColor]
      split_ifs with h
      · exact Fin.le_def.mp (Fin.find_le_of_pos h (Or.inl hvi))
      · exact False.elim (h ⟨i, Or.inl hvi⟩)
    have hc_top : ∀ v i, v i = Fin.last (M + 1) → brouwerColor f M v ≠ i.castSucc := by
      intro v i hvi hcv
      dsimp only [brouwerColor] at hcv
      split_ifs at hcv with hex
      · have hfind : Fin.find _ hex = i := Fin.castSucc_injective n hcv
        rcases hfind ▸ Fin.find_spec hex with hv0 | hlt
        · have := congrArg Fin.val (hvi.symm.trans hv0)
          simp at this
        · have hpt1 : gridPt M v i = 1 := by
            simp only [gridPt, hvi, Fin.val_last, Nat.cast_add, Nat.cast_one]
            exact div_self (by positivity)
          linarith [(hf_maps (gridPt_mem_unitCube M v) i).2]
      · exact Fin.castSucc_ne_last i hcv.symm
    have hmod := kuhn_sperner_parity n M (brouwerColor f M) hc_zero hc_top
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega :
      0 < ((Finset.univ : Finset (KuhnSimplex n M)).filter (isRainbow (brouwerColor f M))).card)
    exact ⟨s, (Finset.mem_filter.mp hs).2⟩
  choose s hs using hex_rainbow
  let xSeq : ℕ → (Fin n → ℝ) := fun M => gridPt M (kuhnVertex (s M) 0)
  have hx_mem : ∀ M, xSeq M ∈ unitCube n := fun M => gridPt_mem_unitCube M _
  have hcube_compact : IsCompact (unitCube n) := by
    have heq : unitCube n = Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [unitCube, Set.mem_univ_pi, Set.mem_ofPred_eq]
    rw [heq]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨xStar, hxStar_mem, φ, hφ_mono, hφ_lim⟩ := hcube_compact.isSeqCompact hx_mem
  have h_inv_tendsto :
      Tendsto (fun r : ℕ => 1 / ((φ r : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    have h_nat : Tendsto (fun r : ℕ => ((φ r : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h_nat
  have h_norm_lim : Tendsto (fun r : ℕ => ‖xSeq (φ r) - xStar‖) atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim
  have h_coord_lim : ∀ (kSeq : ℕ → Fin (n + 1)) (i : Fin n),
      Tendsto (fun r => gridPt (φ r) (kuhnVertex (s (φ r)) (kSeq r)) i) atTop (𝓝 (xStar i)) ∧
        Tendsto (fun r => f (gridPt (φ r) (kuhnVertex (s (φ r)) (kSeq r))) i) atTop
          (𝓝 (f xStar i)) := by
    intro kSeq i
    have hy_lim : Tendsto (fun r => gridPt (φ r) (kuhnVertex (s (φ r)) (kSeq r)))
        atTop (𝓝 xStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_)
        (by simpa only [add_zero] using h_inv_tendsto.add h_norm_lim)
      calc ‖gridPt (φ r) (kuhnVertex (s (φ r)) (kSeq r)) - xStar‖
          ≤ ‖gridPt (φ r) (kuhnVertex (s (φ r)) (kSeq r)) - xSeq (φ r)‖ +
              ‖xSeq (φ r) - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 1 / ((φ r : ℝ) + 1) + ‖xSeq (φ r) - xStar‖ :=
            add_le_add (norm_gridPt_kuhnVertex_sub_le _ _) le_rfl
    have hy_within : Tendsto (fun r => gridPt (φ r) (kuhnVertex (s (φ r)) (kSeq r)))
        atTop (𝓝[unitCube n] xStar) :=
      tendsto_nhdsWithin_iff.mpr ⟨hy_lim, Filter.Eventually.of_forall (fun _ =>
        gridPt_mem_unitCube _ _)⟩
    exact ⟨(tendsto_pi_nhds.mp hy_lim) i,
      (tendsto_pi_nhds.mp ((hf_cont.continuousWithinAt hxStar_mem).tendsto.comp hy_within)) i⟩
  refine ⟨xStar, hxStar_mem, ?_⟩
  ext i
  apply le_antisymm
  · have hex_last : ∀ r : ℕ, ∃ k : Fin (n + 1),
        brouwerColor f (φ r) (kuhnVertex (s (φ r)) k) = Fin.last n :=
      fun r => hs (φ r) (Fin.last n)
    choose kLast hkLast using hex_last
    obtain ⟨hyi_lim, hfy_lim⟩ := h_coord_lim kLast i
    exact le_of_tendsto_of_tendsto hfy_lim hyi_lim
      (Filter.Eventually.of_forall fun r => brouwerColor_eq_last_imp (hkLast r) i)
  · have hex_i : ∀ r : ℕ, ∃ k : Fin (n + 1),
        brouwerColor f (φ r) (kuhnVertex (s (φ r)) k) = i.castSucc :=
      fun r => hs (φ r) i.castSucc
    choose kCoord hkCoord using hex_i
    obtain ⟨hyi_lim, hfy_lim⟩ := h_coord_lim kCoord i
    exact le_of_tendsto_of_tendsto hyi_lim hfy_lim
      (Filter.Eventually.of_forall fun r => brouwerColor_eq_castSucc_imp hf_maps (hkCoord r))

private def simplexSet (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin (m + 1), w i = 1}

private noncomputable def cubeToSimplex {m : ℕ} (w : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  let s : ℝ := max 1 (∑ i : Fin m, w i)
  let w' : Fin m → ℝ := fun i => w i / s
  Fin.cons (1 - ∑ i : Fin m, w' i) w'

private lemma continuous_cubeToSimplex (m : ℕ) : Continuous (@cubeToSimplex m) := by
  have hs_cont : Continuous (fun w : Fin m → ℝ => max (1 : ℝ) (∑ i : Fin m, w i)) :=
    continuous_const.max (continuous_finsetSum _ fun i _ => continuous_apply i)
  have hs_ne : ∀ w : Fin m → ℝ, max (1 : ℝ) (∑ i : Fin m, w i) ≠ 0 :=
    fun _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hw_div : ∀ i : Fin m, Continuous (fun w : Fin m → ℝ =>
      w i / max 1 (∑ j : Fin m, w j)) := fun i =>
    show Continuous ((fun w : Fin m → ℝ => w i) / (fun w => max 1 (∑ j : Fin m, w j))) from
      (continuous_apply i).div hs_cont hs_ne
  refine continuous_pi (fun k => Fin.cases ?_ (fun i => ?_) k)
  · dsimp only [cubeToSimplex]
    have h0_cont : Continuous (fun w : Fin m → ℝ =>
        1 - ∑ i : Fin m, w i / max 1 (∑ j : Fin m, w j)) :=
      show Continuous ((fun _ : Fin m → ℝ => (1 : ℝ)) -
          (fun w => ∑ i : Fin m, w i / max 1 (∑ j : Fin m, w j))) from
        continuous_const.sub (continuous_finsetSum _ fun i _ => hw_div i)
    simpa only [Fin.cons_zero] using h0_cont
  · dsimp only [cubeToSimplex]
    simpa only [Fin.cons_succ] using hw_div i

private lemma cubeToSimplex_mem {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ unitCube m) :
    cubeToSimplex w ∈ simplexSet m := by
  let s : ℝ := max 1 (∑ i : Fin m, w i)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hsum_le : ∑ i : Fin m, w i / s ≤ 1 := by
    rw [← Finset.sum_div]
    exact (div_le_one hs_pos).mpr (le_max_right 1 _)
  refine ⟨fun k => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) k
    · simp only [cubeToSimplex, Fin.cons_zero]; linarith
    · simp only [cubeToSimplex, Fin.cons_succ]; exact div_nonneg (hw i).1 hs_pos.le
  · simp only [cubeToSimplex, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

private lemma cubeToSimplex_tail {m : ℕ} {y : Fin (m + 1) → ℝ} (hy : y ∈ simplexSet m) :
    cubeToSimplex (Fin.tail y) = y := by
  have hsum_tail : ∑ i : Fin m, Fin.tail y i = 1 - y 0 := by
    have h2 := hy.2
    rw [Fin.sum_univ_succ] at h2
    dsimp [Fin.tail]
    linarith
  have hmax : max (1 : ℝ) (∑ i : Fin m, Fin.tail y i) = 1 :=
    max_eq_left (by linarith [hy.1 0])
  ext k
  refine Fin.cases ?_ (fun i => ?_) k
  · dsimp only [cubeToSimplex]
    rw [Fin.cons_zero]
    have hdiv : (∑ j : Fin m, Fin.tail y j / max 1 (∑ l : Fin m, Fin.tail y l)) = 1 - y 0 := by
      rw [hmax]; simpa using hsum_tail
    rw [hdiv]; ring
  · dsimp only [cubeToSimplex]
    rw [Fin.cons_succ, hmax, div_one, Fin.tail]

private lemma brouwer_simplex {m : ℕ} {Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hΦ_cont : ContinuousOn Φ (simplexSet m))
    (hΦ_maps : Set.MapsTo Φ (simplexSet m) (simplexSet m)) :
    ∃ y ∈ simplexSet m, Φ y = y := by
  let g : (Fin m → ℝ) → (Fin m → ℝ) := fun w => Fin.tail (Φ (cubeToSimplex w))
  have htail_cont : Continuous (@Fin.tail m (fun _ => ℝ)) :=
    continuous_pi (fun i => continuous_apply i.succ)
  have hg_cont : ContinuousOn g (unitCube m) :=
    htail_cont.comp_continuousOn (hΦ_cont.comp (continuous_cubeToSimplex m).continuousOn
      (fun _ hw => cubeToSimplex_mem hw))
  have hg_maps : Set.MapsTo g (unitCube m) (unitCube m) := by
    intro w hw i
    have hmem : Φ (cubeToSimplex w) ∈ simplexSet m := hΦ_maps (cubeToSimplex_mem hw)
    have hle_sum : Φ (cubeToSimplex w) i.succ ≤ ∑ j : Fin (m + 1), Φ (cubeToSimplex w) j :=
      Finset.single_le_sum (fun j _ => hmem.1 j) (Finset.mem_univ i.succ)
    dsimp only [g, Fin.tail]
    exact ⟨hmem.1 i.succ, by linarith [hmem.2]⟩
  obtain ⟨wStar, hwStar, hgw⟩ := brouwer_unitCube hg_cont hg_maps
  let yStar := cubeToSimplex wStar
  have hyStar_mem : yStar ∈ simplexSet m := cubeToSimplex_mem hwStar
  refine ⟨yStar, hyStar_mem, ?_⟩
  have htail_eq : Fin.tail (Φ yStar) = wStar := hgw
  calc Φ yStar = cubeToSimplex (Fin.tail (Φ yStar)) :=
        (cubeToSimplex_tail (hΦ_maps hyStar_mem)).symm
    _ = cubeToSimplex wStar := by rw [htail_eq]
    _ = yStar := rfl

/-! ### Public theorems: the Schauder projection and Schauder's fixed-point theorem -/

private noncomputable def schauderWeight {X : Type*} [NormedAddCommGroup X]
    (ε : ℝ) (x u : X) : ℝ :=
  max 0 (ε - ‖u - x‖)

private lemma continuous_schauderWeight {X : Type*} [NormedAddCommGroup X] (ε : ℝ) (x : X) :
    Continuous (schauderWeight ε x) :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)

private lemma schauderWeight_nonneg {X : Type*} [NormedAddCommGroup X] (ε : ℝ) (x u : X) :
    0 ≤ schauderWeight ε x u :=
  le_max_left 0 _

private lemma schauderWeight_pos_iff {X : Type*} [NormedAddCommGroup X] {ε : ℝ} {x u : X} :
    0 < schauderWeight ε x u ↔ ‖u - x‖ < ε := by
  simp [schauderWeight]

private lemma exists_schauder_cover {X : Type*} [NormedAddCommGroup X]
    {K : Set X} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset X, s.Nonempty ∧ (s : Set X) ⊆ K ∧ ∀ u ∈ K, ∃ x ∈ s, ‖u - x‖ < ε := by
  classical
  obtain ⟨s₀, hs₀_sub, hs₀_fin, hs₀_cov⟩ :=
    hK_compact.elim_finite_subcover_image (fun x _ => Metric.isOpen_ball)
      (fun u hu => Set.mem_iUnion₂.mpr ⟨u, hu, Metric.mem_ball_self hε⟩)
  let s : Finset X := hs₀_fin.toFinset
  have hs_cov : ∀ u ∈ K, ∃ x ∈ s, ‖u - x‖ < ε := by
    intro u hu
    obtain ⟨x, hxs₀, hux⟩ := Set.mem_iUnion₂.mp (hs₀_cov hu)
    exact ⟨x, hs₀_fin.mem_toFinset.mpr hxs₀, by simpa [dist_eq_norm] using hux⟩
  obtain ⟨u₀, hu₀⟩ := hK_ne
  obtain ⟨x₀, hx₀s, _⟩ := hs_cov u₀ hu₀
  exact ⟨s, ⟨x₀, hx₀s⟩, by simpa [s] using hs₀_sub, hs_cov⟩

private lemma norm_schauder_sum_sub_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} (t : Finset ι) (z : ι → X) {ε : ℝ} {u : X}
    (hex : ∃ i ∈ t, ‖u - z i‖ < ε) :
    let denom : ℝ := ∑ i ∈ t, schauderWeight ε (z i) u
    ‖(∑ i ∈ t, (schauderWeight ε (z i) u / denom) • z i) - u‖ < ε := by
  intro denom
  obtain ⟨i₁, hi₁t, hui₁⟩ := hex
  have hwi₁ : 0 < schauderWeight ε (z i₁) u := schauderWeight_pos_iff.mpr hui₁
  have hdenom_pos : 0 < denom := lt_of_lt_of_le hwi₁
    (Finset.single_le_sum (fun i _ => schauderWeight_nonneg ε (z i) u) hi₁t)
  let w : ι → ℝ := fun i => schauderWeight ε (z i) u / denom
  have hw_nonneg : ∀ i ∈ t, 0 ≤ w i := fun i _ =>
    div_nonneg (schauderWeight_nonneg ε (z i) u) hdenom_pos.le
  have hw_sum : ∑ i ∈ t, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self (ne_of_gt hdenom_pos)
  have hdiff : (∑ i ∈ t, w i • z i) - u = ∑ i ∈ t, w i • (z i - u) := by
    have hu1 : u = ∑ i ∈ t, w i • u := by rw [← Finset.sum_smul, hw_sum, one_smul]
    calc (∑ i ∈ t, w i • z i) - u = (∑ i ∈ t, w i • z i) - ∑ i ∈ t, w i • u := by rw [← hu1]
      _ = ∑ i ∈ t, (w i • z i - w i • u) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i ∈ t, w i • (z i - u) := Finset.sum_congr rfl (fun i _ => (smul_sub _ _ _).symm)
  change ‖(∑ i ∈ t, w i • z i) - u‖ < ε
  rw [hdiff]
  have hwi₁_pos : 0 < w i₁ := div_pos hwi₁ hdenom_pos
  have hnorm_i₁ : ‖z i₁ - u‖ < ε := by rwa [norm_sub_rev]
  calc ‖∑ i ∈ t, w i • (z i - u)‖
      ≤ ∑ i ∈ t, ‖w i • (z i - u)‖ := norm_sum_le t _
    _ = ∑ i ∈ t, w i * ‖z i - u‖ := Finset.sum_congr rfl (fun i hit => by
        rw [norm_smul, Real.norm_of_nonneg (hw_nonneg i hit)])
    _ < ∑ i ∈ t, w i * ε := by
        refine Finset.sum_lt_sum (fun i hit => ?_)
          ⟨i₁, hi₁t, mul_lt_mul_of_pos_left hnorm_i₁ hwi₁_pos⟩
        rcases eq_or_lt_of_le (hw_nonneg i hit) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · have hw_pos : 0 < schauderWeight ε (z i) u := by
            by_contra hle
            have hw0 : schauderWeight ε (z i) u = 0 :=
              le_antisymm (not_lt.mp hle) (schauderWeight_nonneg ε (z i) u)
            have : w i = 0 := by simp [w, hw0]
            linarith
          have hlt : ‖z i - u‖ < ε := by rw [norm_sub_rev]; exact schauderWeight_pos_iff.mp hw_pos
          exact mul_le_mul_of_nonneg_left hlt.le hpos.le
    _ = (∑ i ∈ t, w i) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [hw_sum, one_mul]

/-- **Schauder Projection** (`Schauder-Projection`, Evans, *Partial Differential Equations*,
2nd ed., Section 9.2.2, Proof of Theorem 3, Step 1, p. 538): for any nonempty compact subset
`K ⊆ X` of a real normed space and any `ε > 0`, there exist a nonempty finite subset `s ⊆ K` and a
map `P : X → X`, continuous on `K`, mapping `K` into `convexHull ℝ (s : Set X)` with
`‖P u - u‖ < ε` for all `u ∈ K`. -/
theorem schauder_projection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (P : X → X), s.Nonempty ∧ (s : Set X) ⊆ K ∧ ContinuousOn P K ∧
      Set.MapsTo P K (convexHull ℝ (s : Set X)) ∧ ∀ u ∈ K, ‖P u - u‖ < ε := by
  obtain ⟨s, hs_ne, hs_sub, hs_cov⟩ := exists_schauder_cover hK_ne hK_compact hε
  let denom : X → ℝ := fun u => ∑ y ∈ s, schauderWeight ε y u
  have hdenom_pos : ∀ u ∈ K, 0 < denom u := by
    intro u hu
    obtain ⟨x, hxs, hux⟩ := hs_cov u hu
    exact lt_of_lt_of_le (schauderWeight_pos_iff.mpr hux)
      (Finset.single_le_sum (fun y _ => schauderWeight_nonneg ε y u) hxs)
  let α : X → X → ℝ := fun x u => schauderWeight ε x u / denom u
  let P : X → X := fun u => ∑ x ∈ s, α x u • x
  have hdenom_cont : Continuous denom :=
    continuous_finsetSum s (fun y _ => continuous_schauderWeight ε y)
  have hP_cont : ContinuousOn P K :=
    continuousOn_finsetSum s (fun x _ =>
      ((continuous_schauderWeight ε x).continuousOn.div hdenom_cont.continuousOn
        (fun u hu => ne_of_gt (hdenom_pos u hu))).smul continuousOn_const)
  have hP_maps : Set.MapsTo P K (convexHull ℝ (s : Set X)) := by
    intro u hu
    have hsum : ∑ x ∈ s, α x u = 1 := by
      simp only [α, ← Finset.sum_div]
      exact div_self (ne_of_gt (hdenom_pos u hu))
    have hnonneg : ∀ x ∈ s, 0 ≤ α x u := fun x _ =>
      div_nonneg (schauderWeight_nonneg ε x u) (hdenom_pos u hu).le
    exact (convex_convexHull ℝ (s : Set X)).sum_mem hnonneg hsum
      (fun x hxs => subset_convexHull ℝ (s : Set X) hxs)
  exact ⟨s, P, hs_ne, hs_sub, hP_cont, hP_maps, fun u hu =>
    norm_schauder_sum_sub_lt s id (hs_cov u hu)⟩

/-- **Schauder's Fixed Point Theorem** (`Schauder-Fixed-Point`, Evans, *Partial Differential
Equations*, 2nd ed., Section 9.2, Theorem 3, p. 538): if `K` is a nonempty, compact, convex subset
of a real normed space `X`, and `A : X → X` is continuous on `K` and maps `K` into `K`, then `A`
has a fixed point in `K`.

Where this differs from the source's wording:
1. `(hK_ne : K.Nonempty)` is added explicitly because `K = ∅` is compact and convex while admitting
   no point `u ∈ K` (nonemptiness is used implicitly in Steps 1 and 3 of Evans's proof).
2. A self-map of `K` is represented by `A : X → X` with `ContinuousOn A K` and `Set.MapsTo A K K`,
   which is equivalent to a continuous map `K → K` for nonempty `K` and avoids subtype coercions.
3. `[CompleteSpace X]` is omitted because `IsCompact K` already implies completeness of `K`. -/
theorem schauder_fixed_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    {A : X → X} (hA_cont : ContinuousOn A K) (hA_maps : Set.MapsTo A K K) :
    ∃ u ∈ K, A u = u := by
  have hex_approx : ∀ k : ℕ, ∃ u ∈ K, ‖A u - u‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := div_pos one_pos (by positivity)
    obtain ⟨s, hs_ne, hs_sub, hs_cov⟩ := exists_schauder_cover hK_ne hK_compact hε
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs_ne.card_pos.ne'
    let e : Fin (m + 1) ≃ s := (s.equivFin.trans (finCongr hm)).symm
    let denom : X → ℝ := fun u => ∑ i : Fin (m + 1), schauderWeight ε (e i : X) u
    have hcov_fin : ∀ u ∈ K, ∃ i ∈ (Finset.univ : Finset (Fin (m + 1))), ‖u - (e i : X)‖ < ε := by
      intro u hu
      obtain ⟨x, hxs, hux⟩ := hs_cov u hu
      exact ⟨e.symm ⟨x, hxs⟩, Finset.mem_univ _, by simpa using hux⟩
    have hdenom_pos : ∀ u ∈ K, 0 < denom u := by
      intro u hu
      obtain ⟨i, _, hui⟩ := hcov_fin u hu
      exact lt_of_lt_of_le (schauderWeight_pos_iff.mpr hui)
        (Finset.single_le_sum (fun j _ => schauderWeight_nonneg ε (e j : X) u) (Finset.mem_univ i))
    let E : (Fin (m + 1) → ℝ) → X := fun w => ∑ i : Fin (m + 1), w i • (e i : X)
    have hE_cont : Continuous E :=
      continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
    have hE_mem : ∀ w ∈ simplexSet m, E w ∈ K := fun w hw =>
      hK_convex.sum_mem (fun i _ => hw.1 i) hw.2 (fun i _ => hs_sub (e i).2)
    let Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun w i =>
      schauderWeight ε (e i : X) (A (E w)) / denom (A (E w))
    have hAE_cont : ContinuousOn (fun w => A (E w)) (simplexSet m) :=
      hA_cont.comp hE_cont.continuousOn hE_mem
    have hAE_mem : ∀ w ∈ simplexSet m, A (E w) ∈ K := fun w hw => hA_maps (hE_mem w hw)
    have hdenom_cont : Continuous denom :=
      continuous_finsetSum _ (fun i _ => continuous_schauderWeight ε (e i : X))
    have hΦ_cont : ContinuousOn Φ (simplexSet m) :=
      continuousOn_pi.mpr (fun i =>
        ((continuous_schauderWeight ε (e i : X)).comp_continuousOn hAE_cont).div
          (hdenom_cont.comp_continuousOn hAE_cont)
          (fun w hw => ne_of_gt (hdenom_pos _ (hAE_mem w hw))))
    have hΦ_maps : Set.MapsTo Φ (simplexSet m) (simplexSet m) := by
      intro w hw
      have hpos := hdenom_pos _ (hAE_mem w hw)
      refine ⟨fun i => div_nonneg (schauderWeight_nonneg ε _ _) hpos.le, ?_⟩
      simp only [Φ, ← Finset.sum_div]
      exact div_self (ne_of_gt hpos)
    obtain ⟨wStar, hwStar, hΦw⟩ := brouwer_simplex hΦ_cont hΦ_maps
    refine ⟨E wStar, hE_mem wStar hwStar, ?_⟩
    have hrew : ‖A (E wStar) - E wStar‖ = ‖E (Φ wStar) - A (E wStar)‖ := by
      rw [norm_sub_rev, hΦw]
    rw [hrew]
    exact norm_schauder_sum_sub_lt Finset.univ (fun i : Fin (m + 1) => (e i : X))
      (hcov_fin (A (E wStar)) (hAE_mem wStar hwStar))
  choose uSeq hu_mem hu_err using hex_approx
  obtain ⟨uStar, huStar_mem, φ, hφ_mono, hφ_lim⟩ := hK_compact.isSeqCompact hu_mem
  have hAu_lim : Tendsto (fun j => A (uSeq (φ j))) atTop (𝓝 (A uStar)) :=
    (hA_cont.continuousWithinAt huStar_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Filter.Eventually.of_forall (fun j => hu_mem (φ j))⟩)
  have h_inv_tendsto :
      Tendsto (fun j : ℕ => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    have h_nat : Tendsto (fun j : ℕ => ((φ j : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h_nat
  have hdiff_lim : Tendsto (fun j => A (uSeq (φ j)) - uSeq (φ j)) atTop (𝓝 (0 : X)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h_inv_tendsto
    simpa using (hu_err (φ j)).le
  have hAu_lim' : Tendsto (fun j => A (uSeq (φ j))) atTop (𝓝 uStar) := by
    simpa using hdiff_lim.add hφ_lim
  exact ⟨uStar, huStar_mem, tendsto_nhds_unique hAu_lim hAu_lim'⟩

end AnalysisBase.FixedPoints
