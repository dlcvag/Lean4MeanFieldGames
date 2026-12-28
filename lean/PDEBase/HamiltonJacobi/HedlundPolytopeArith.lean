/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HedlundPolytopeBuild

/-!
# The arithmetic of the Hedlund polytope construction

The book's Step 1 chooses base points `y_i` so that the orbits `y_i + ℝ q_i + ℤⁿ` are pairwise
disjoint (this is where `n ≥ 3` enters) and uses that the `q_i` are rational so that the orbits are
closed. This file produces the `HedlundPolytope.Data` of `HedlundPolytopeTrig.lean` from rational
vectors `q i`:

* each `q i` has an integer multiple `N q i = k i ∈ ℤⁿ`, so the orbit closes up;
* if `k i a ≠ 0`, the integer vectors `k i a e_b - k i b e_a` are orthogonal to `q i` and
  span its orthogonal complement (`mkData`, field `rep`);
* two orbits share an integer vector orthogonal to both `q i` and `q j` (`exists_orth_int`, by
  Siegel's lemma, since `n ≥ 3`), and the base points are chosen so that the shared vector sees
  them at a non-integral distance (field `sep`).

## Main declarations

* `PDEBase.HamiltonJacobi.HedlundPolytope.exists_data`
-/

set_option autoImplicit false

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi.HedlundPolytope

open AnalysisBase.Domains

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A rational vector has an integer multiple in `ℤⁿ`. -/
lemma exists_lattice_multiple {n : ℕ} {q : E n} (hq : ∀ j, ∃ r : ℚ, q j = r) :
    ∃ N : ℕ, 0 < N ∧ ∃ k : Fin n → ℤ, (N : ℝ) • q = latticePoint k := by
  choose r hr using hq
  have hz : ∀ j, ∃ z : ℤ, ((∏ i, (r i).den : ℕ) : ℚ) * r j = z := fun j => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (r i).den) (Finset.mem_univ j)
    refine ⟨(r j).num * c, ?_⟩
    rw [hc]
    push_cast
    have := Rat.den_mul_eq_num (r j)
    calc ((r j).den : ℚ) * c * r j = c * (((r j).den : ℚ) * r j) := by ring
      _ = _ := by rw [this]; ring
  choose z hz using hz
  refine ⟨∏ i, (r i).den, Finset.prod_pos fun j _ => (r j).den_pos, z, ?_⟩
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul, hr j]
  have := congrArg (fun x : ℚ => (x : ℝ)) (hz j)
  simpa using this

/-- Two integer vectors have a common nonzero integer orthogonal vector when `n ≥ 3`. -/
lemma exists_orth_int {n : ℕ} (hn : 3 ≤ n) (r s : Fin n → ℤ) :
    ∃ m : Fin n → ℤ, m ≠ 0 ∧ ∑ j, m j * r j = 0 ∧ ∑ j, m j * s j = 0 := by
  let A : Matrix (Fin 2) (Fin n) ℤ := fun a b => if a = 0 then r b else s b
  have hcard : Fintype.card (Fin 2) < Fintype.card (Fin n) := by simp; omega
  obtain ⟨t, ht0, htA, -⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hcard (by simp)
  refine ⟨t, ht0, ?_, ?_⟩
  · have := congrFun htA 0
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using this
  · have := congrFun htA 1
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using this

lemma inner_latticePoint_eq {n : ℕ} {q : E n} {N : ℕ} (hN : 0 < N) {k : Fin n → ℤ}
    (hk : (N : ℝ) • q = latticePoint k) (m : Fin n → ℤ) :
    ⟪latticePoint m, q⟫ = ((∑ j, m j * k j : ℤ) : ℝ) / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [eq_div_iff hN', ← Data.inner_latticePoint, ← hk, inner_smul_right]
  ring

lemma inner_latticePoint_eq_zero {n : ℕ} {q : E n} {N : ℕ} (hN : 0 < N) {k : Fin n → ℤ}
    (hk : (N : ℝ) • q = latticePoint k) {m : Fin n → ℤ} (h : ∑ j, m j * k j = 0) :
    ⟪latticePoint m, q⟫ = 0 := by
  rw [inner_latticePoint_eq hN hk, h]
  simp

/-- A vector not orthogonal to any of finitely many nonzero integer vectors. -/
lemma exists_not_orth {n : ℕ} (hn : 0 < n) {ι : Type*} [Finite ι] (m : ι → ι → Fin n → ℤ)
    (hm : ∀ i j, i ≠ j → m i j ≠ 0) :
    ∃ u : E n, ∀ i j, i ≠ j → ⟪latticePoint (m i j), u⟫ ≠ 0 := by
  classical
  let f : ι × ι → Module.Dual ℝ (E n) := fun ij =>
    if ij.1 = ij.2 then innerₛₗ ℝ (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))
    else innerₛₗ ℝ (latticePoint (m ij.1 ij.2))
  have hf : ∀ ij, ∃ x, f ij x ≠ 0 := by
    intro ij
    by_cases h : ij.1 = ij.2
    · refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
      simp [f, h]
    · refine ⟨latticePoint (m ij.1 ij.2), ?_⟩
      have hne : latticePoint (m ij.1 ij.2) ≠ 0 := by
        intro h0
        apply hm _ _ h
        funext j
        have := congrArg (fun v : E n => v j) h0
        simpa [latticePoint] using this
      simpa [f, h] using hne
  obtain ⟨u, hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hf
  refine ⟨u, fun i j hij => ?_⟩
  have := hu (i, j)
  simpa [f, hij] using this

/-- Small steps along a line avoid the integers. -/
lemma not_cos_eq_one_of_abs_lt_one {w : ℝ} (hw : w ≠ 0) (hlt : |w| < 1) :
    Real.cos (2 * Real.pi * w) ≠ 1 := by
  intro hcos
  obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).1 hcos
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hzw : (z : ℝ) = w := by
    have : (z : ℝ) * (2 * Real.pi) = w * (2 * Real.pi) := by linarith
    exact mul_right_cancel₀ hpi this
  have hz0 : z = 0 := by
    rw [← hzw] at hlt
    have : |z| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp this
  rw [hz0] at hzw
  exact hw (by simpa using hzw.symm)

/-- The base points: for finitely many nonzero integer vectors `m i j` there are points `y i` with
`m i j · (y j - y i) ∉ ℤ` for `i ≠ j`. They are `y i = κ e(i) u`, where `u` is not orthogonal to
any `m i j`, `e` numbers the indices, and `κ` is small. -/
lemma exists_basePoints {n : ℕ} (hn : 0 < n) {ι : Type*} [Finite ι] (m : ι → ι → Fin n → ℤ)
    (hm : ∀ i j, i ≠ j → m i j ≠ 0) :
    ∃ y : ι → E n, ∀ i j, i ≠ j →
      Real.cos (2 * Real.pi * ⟪latticePoint (m i j), y j - y i⟫) ≠ 1 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨u, hu'⟩ := exists_not_orth hn m hm
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
  obtain ⟨C, hC0, hmem⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, |⟪latticePoint (m i j), u⟫| ≤ C := by
    obtain ⟨C, hC⟩ := (Set.finite_range
      (fun ij : ι × ι => |⟪latticePoint (m ij.1 ij.2), u⟫|)).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun i j =>
      (hC ⟨(i, j), rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ C * (κ * Fintype.card ι) < 1 := by
    have hC1 : 0 < C + 1 := by linarith
    have hc1 : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
    refine ⟨1 / (((Fintype.card ι : ℝ) + 1) * (C + 1)), one_div_pos.2 (mul_pos hc1 hC1), ?_⟩
    have h1 : C * (1 / (((Fintype.card ι : ℝ) + 1) * (C + 1)) * Fintype.card ι) =
        (C / (C + 1)) * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by
      field_simp
    rw [h1]
    have h2 : C / (C + 1) < 1 := by rw [div_lt_one hC1]; linarith
    have h3 : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) < 1 := by
      rw [div_lt_one hc1]; linarith
    have h4 : 0 ≤ (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) :=
      div_nonneg (Nat.cast_nonneg _) hc1.le
    have h5 : 0 ≤ C / (C + 1) := div_nonneg hC0 hC1.le
    nlinarith
  refine ⟨fun i => (κ * ((e i : ℕ) : ℝ)) • u, fun i j hij => ?_⟩
  have hwe : ⟪latticePoint (m i j), (κ * ((e j : ℕ) : ℝ)) • u - (κ * ((e i : ℕ) : ℝ)) • u⟫ =
      ⟪latticePoint (m i j), u⟫ * (κ * (((e j : ℕ) : ℝ) - ((e i : ℕ) : ℝ))) := by
    rw [← sub_smul, inner_smul_right]
    ring
  change Real.cos (2 * Real.pi * ⟪latticePoint (m i j),
    (κ * ((e j : ℕ) : ℝ)) • u - (κ * ((e i : ℕ) : ℝ)) • u⟫) ≠ 1
  rw [hwe]
  have hne : (e j : ℕ) ≠ (e i : ℕ) := fun h => hij (e.injective (Fin.ext h)).symm
  have hne' : ((e j : ℕ) : ℝ) - ((e i : ℕ) : ℝ) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hne
  refine not_cos_eq_one_of_abs_lt_one (mul_ne_zero (hu' i j hij) (mul_ne_zero hκ0.ne' hne')) ?_
  have hdiff : |((e j : ℕ) : ℝ) - ((e i : ℕ) : ℝ)| ≤ Fintype.card ι := by
    have h1 : ((e j : ℕ) : ℝ) < Fintype.card ι := by exact_mod_cast (e j).2
    have h2 : ((e i : ℕ) : ℝ) < Fintype.card ι := by exact_mod_cast (e i).2
    have h3 : (0 : ℝ) ≤ ((e j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((e i : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_mul, abs_of_pos hκ0]
  calc |⟪latticePoint (m i j), u⟫| * (κ * |((e j : ℕ) : ℝ) - ((e i : ℕ) : ℝ)|)
      ≤ C * (κ * Fintype.card ι) :=
        mul_le_mul (hmem i j) (mul_le_mul_of_nonneg_left hdiff hκ0.le) (by positivity) hC0
    _ < 1 := hκ

/-- The integer vectors `k_a e_b - k_b e_a` are orthogonal to `q` and represent its orthogonal
complement: the identity behind field `rep` of `Data`. -/
lemma rep_aux {n : ℕ} {q : E n} (hq : q ≠ 0) {N : ℕ} {k : Fin n → ℤ}
    (hk : (N : ℝ) • q = latticePoint k) {a : Fin n} (ha : k a ≠ 0) (p : E n) :
    ∑ b : Fin n, ((p b - (⟪p, q⟫ / ‖q‖ ^ 2) * q b) / (k a : ℝ)) •
        latticePoint (fun j => (if j = b then k a else 0) - (if j = a then k b else 0)) =
      p - (⟪p, q⟫ / ‖q‖ ^ 2) • q := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hka : (k a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hkb : ∀ b, (k b : ℝ) = N * q b := fun b => by
    have := congrArg (fun v : E n => v b) hk
    simpa [latticePoint] using this.symm
  have hs : ∑ b, (p b - (⟪p, q⟫ / ‖q‖ ^ 2) * q b) * q b = 0 := by
    have h1 : ∑ b, p b * q b = ⟪p, q⟫ := by
      simp [PiLp.inner_apply, mul_comm]
    have h2 : ∑ b, q b * q b = ‖q‖ ^ 2 := by
      have h := real_inner_self_eq_norm_sq q
      rw [← h, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [sq]
    calc ∑ b, (p b - (⟪p, q⟫ / ‖q‖ ^ 2) * q b) * q b
        = ∑ b, p b * q b - (⟪p, q⟫ / ‖q‖ ^ 2) * ∑ b, q b * q b := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [h1, h2]; field_simp; ring
  ext j
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    latticePoint]
  have hsum : ∑ b, ((p b - (⟪p, q⟫ / ‖q‖ ^ 2) * q b) / (k a : ℝ)) *
      (((if j = b then k a else 0) - (if j = a then k b else 0) : ℤ) : ℝ) =
      (p j - (⟪p, q⟫ / ‖q‖ ^ 2) * q j) -
        (if j = a then (∑ b, (p b - (⟪p, q⟫ / ‖q‖ ^ 2) * q b) * (k b : ℝ)) / (k a : ℝ) else 0) := by
    simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp only [ite_true]
        field_simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    · by_cases hj : j = a
      · simp only [hj, ite_true]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      · simp [hj]
  rw [hsum]
  have hz : ∑ b, (p b - (⟪p, q⟫ / ‖q‖ ^ 2) * q b) * (k b : ℝ) = 0 := by
    simp only [hkb]
    rw [show ∑ b, (p b - (⟪p, q⟫ / ‖q‖ ^ 2) * q b) * ((N : ℝ) * q b) =
      N * ∑ b, (p b - (⟪p, q⟫ / ‖q‖ ^ 2) * q b) * q b by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring, hs]
    ring
  rw [hz]
  simp

/-- **The data of the construction** for nonzero rational vectors `q i` in `ℝⁿ`, `n ≥ 3`. -/
theorem exists_data {n : ℕ} (hn : 3 ≤ n) {ι : Type*} [Fintype ι] (q : ι → E n)
    (hq0 : ∀ i, q i ≠ 0) (hrat : ∀ i j, ∃ r : ℚ, q i j = r) :
    ∃ D : Data n ι (Fin n ⊕ (ι × ι)), D.q = q := by
  classical
  choose N hNpos k hk using fun i => exists_lattice_multiple (hrat i)
  have hkq : ∀ i b, ((k i b : ℤ) : ℝ) = N i * q i b := fun i b => by
    have := congrArg (fun v : E n => v b) (hk i)
    simpa [latticePoint] using this.symm
  have ha : ∀ i, ∃ a, k i a ≠ 0 := by
    intro i
    by_contra hcon
    push Not at hcon
    apply hq0 i
    ext b
    have h1 := hkq i b
    rw [hcon b] at h1
    have hN : (N i : ℝ) ≠ 0 := by exact_mod_cast (hNpos i).ne'
    simpa [hN] using h1.symm
  choose a ha using ha
  have hms : ∀ i j, ∃ m : Fin n → ℤ, i ≠ j →
      (m ≠ 0 ∧ ⟪latticePoint m, q i⟫ = 0 ∧ ⟪latticePoint m, q j⟫ = 0) := by
    intro i j
    obtain ⟨m, hm0, hm1, hm2⟩ := exists_orth_int hn (k i) (k j)
    exact ⟨m, fun _ => ⟨hm0, inner_latticePoint_eq_zero (hNpos i) (hk i) hm1,
      inner_latticePoint_eq_zero (hNpos j) (hk j) hm2⟩⟩
  choose ms hms using hms
  obtain ⟨y, hy⟩ := exists_basePoints (by omega : 0 < n) ms fun i j hij => (hms i j hij).1
  refine ⟨{ q := q
            y₀ := y
            freq := fun i κ => match κ with
              | Sum.inl b => fun j =>
                (if j = b then k i (a i) else 0) - (if j = a i then k i b else 0)
              | Sum.inr (j, j') => if (j ≠ j' ∧ (i = j ∨ i = j')) then ms j j' else 0
            coef := fun i κ => match κ with
              | Sum.inl b =>
                { toFun := fun p => (p b - (⟪p, q i⟫ / ‖q i‖ ^ 2) * q i b) / (k i (a i) : ℝ)
                  map_add' := fun p p' => by
                    simp only [PiLp.add_apply, inner_add_left]
                    ring
                  map_smul' := fun c p => by
                    simp only [PiLp.smul_apply, smul_eq_mul, inner_smul_left, RingHom.id_apply]
                    simp
                    ring }
              | Sum.inr _ => 0
            q_ne := hq0
            orth := ?_
            rep := ?_
            sep := ?_ }, rfl⟩
  · intro i κ
    rcases κ with b | ⟨j, j'⟩
    · simp only
      rw [inner_latticePoint_eq (hNpos i) (hk i)]
      have : ∑ x, (((if x = b then k i (a i) else 0) - (if x = a i then k i b else 0) : ℤ)) *
          k i x = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      rw [this]
      simp
    · simp only
      by_cases h : j ≠ j' ∧ (i = j ∨ i = j')
      · rw [if_pos h]
        rcases h with ⟨hjj, hij | hij⟩
        · subst hij; exact (hms _ _ hjj).2.1
        · subst hij; exact (hms _ _ hjj).2.2
      · have h0 : latticePoint (0 : Fin n → ℤ) = 0 := by ext j; simp
        simp only [h, ite_false, h0, inner_zero_left]
  · intro i p
    rw [Fintype.sum_sum_type]
    change ∑ b : Fin n, ((p b - (⟪p, q i⟫ / ‖q i‖ ^ 2) * q i b) / (k i (a i) : ℝ)) •
        latticePoint (fun j => (if j = b then k i (a i) else 0) - (if j = a i then k i b else 0))
        + ∑ x : ι × ι, (0 : ℝ) • latticePoint (if (x.1 ≠ x.2 ∧ (i = x.1 ∨ i = x.2))
          then ms x.1 x.2 else 0) = _
    simp only [zero_smul, Finset.sum_const_zero, add_zero]
    exact rep_aux (hq0 i) (hk i) (ha i) p
  · intro i j hij
    refine ⟨Sum.inr (i, j), Sum.inr (i, j), ?_, ?_⟩
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, true_and, true_or, ite_true]
      exact hy i j hij

end PDEBase.HamiltonJacobi.HedlundPolytope

end
