/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ProjectiveLimit

/-!
# Kolmogorov's extension theorem

Øksendal, *Stochastic Differential Equations*, Theorem 2.1.5, p. 11. For all distinct times
`t₁, …, t_k` of a parameter set `T` let `ν_{t₁,…,t_k}` be a probability measure on `(ℝⁿ)^k`,
consistent under permutations of the times (K1) and under adding times (K2). Then some probability
space carries a process `X` whose finite-dimensional distributions are the `ν_{t₁,…,t_k}`. The book
allows repeated times, and read so the theorem is false; it is stated here for distinct times, as
Kolmogorov's theorem usually is.

The proof lists the times of each finite set `J` of times in the order of `J.equivFin`, and carries
the law `ν` of that list to the subproduct indexed by `J`. (K1) shows that the result doesn't depend
on the order chosen (`finsetLaw_eq`), and (K2) then makes the family projective. Its projective
limit, given by `AnalysisBase.Stochastic.exists_isProjectiveLimit`, is the law of the coordinate
process on the product `T → ℝⁿ`.

## Main results

* `AnalysisBase.Stochastic.exists_process_of_consistent`: Kolmogorov's extension theorem
  (Øksendal, Theorem 2.1.5, for distinct times).
-/

open MeasureTheory
open scoped Finset

namespace AnalysisBase.Stochastic

section Consistent

variable {T E : Type*} [MeasurableSpace E] (ν : ∀ k : ℕ, (Fin k → T) → Measure (Fin k → E))

/-- Reading the coordinates of a point of a product through a map `g` of index types is
measurable. -/
private theorem measurable_precomp {ι κ : Type*} (g : κ → ι) :
    Measurable fun (x : ι → E) (j : κ) ↦ x (g j) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (g j)

/-- Two finite measures on a finite product that agree on the products of measurable sets are
equal. -/
private theorem measure_eq_of_univ_pi {κ : Type*} [Finite κ] {α : κ → Type*}
    [∀ i, MeasurableSpace (α i)] {μ₁ μ₂ : Measure (∀ i, α i)} [IsFiniteMeasure μ₁]
    (h : ∀ F : ∀ i, Set (α i), (∀ i, MeasurableSet (F i)) →
      μ₁ (Set.univ.pi F) = μ₂ (Set.univ.pi F)) :
    μ₁ = μ₂ := by
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨F, hF, rfl⟩
    exact h F fun i ↦ hF i (Set.mem_univ i)
  · simpa only [Set.pi_univ] using h (fun _ ↦ Set.univ) fun _ ↦ MeasurableSet.univ

/-- (K1) as an identity of measures: permuting the times permutes the coordinates. -/
private theorem map_comp_perm
    (hν : ∀ k (t : Fin k → T), Function.Injective t → IsProbabilityMeasure (ν k t))
    (hK1 : ∀ k (t : Fin k → T), Function.Injective t → ∀ (σ : Equiv.Perm (Fin k))
      (F : Fin k → Set E), (∀ i, MeasurableSet (F i)) →
        ν k (t ∘ σ) (Set.univ.pi F) = ν k t (Set.univ.pi (F ∘ σ.symm)))
    {k : ℕ} {t : Fin k → T} (ht : Function.Injective t) (σ : Equiv.Perm (Fin k)) :
    ν k (t ∘ σ) = (ν k t).map fun x i ↦ x (σ i) := by
  have := hν k (t ∘ σ) (ht.comp σ.injective)
  refine measure_eq_of_univ_pi fun F hF ↦ ?_
  rw [hK1 k t ht σ F hF, Measure.map_apply (measurable_precomp σ) (MeasurableSet.univ_pi hF)]
  congr 1
  ext x
  simp only [Set.mem_univ_pi, Set.mem_preimage, Function.comp_apply]
  exact ⟨fun h i ↦ by simpa using h (σ i), fun h i ↦ by simpa using h (σ.symm i)⟩

/-- (K2) as an identity of measures: dropping the last times drops the last coordinates. -/
private theorem map_comp_castAdd
    (hν : ∀ k (t : Fin k → T), Function.Injective t → IsProbabilityMeasure (ν k t))
    (hK2 : ∀ k m (t : Fin (k + m) → T), Function.Injective t →
      ∀ F : Fin k → Set E, (∀ i, MeasurableSet (F i)) →
        ν k (t ∘ Fin.castAdd m) (Set.univ.pi F) =
          ν (k + m) t (Set.univ.pi (Fin.append F fun _ ↦ Set.univ)))
    {k m : ℕ} {t : Fin (k + m) → T} (ht : Function.Injective t) :
    ν k (t ∘ Fin.castAdd m) = (ν (k + m) t).map fun x i ↦ x (Fin.castAdd m i) := by
  have := hν k (t ∘ Fin.castAdd m) (ht.comp (Fin.castAdd_injective k m))
  refine measure_eq_of_univ_pi fun F hF ↦ ?_
  rw [hK2 k m t ht F hF, Measure.map_apply (measurable_precomp (Fin.castAdd m))
    (MeasurableSet.univ_pi hF)]
  congr 1
  ext x
  simp only [Set.mem_univ_pi, Set.mem_preimage]
  rw [Fin.forall_fin_add]
  simp

/-- The law of the times of a finite set `J`, listed in the order of `J.equivFin`, carried to the
subproduct indexed by `J`. -/
private noncomputable def finsetLaw (J : Finset T) : Measure (∀ _ : J, E) :=
  (ν #J fun i ↦ (J.equivFin.symm i : T)).map fun x j ↦ x (J.equivFin j)

/-- The laws `finsetLaw ν J` are probability measures, since the times of `J` are distinct. -/
private theorem isProbabilityMeasure_finsetLaw
    (hν : ∀ k (t : Fin k → T), Function.Injective t → IsProbabilityMeasure (ν k t))
    (J : Finset T) : IsProbabilityMeasure (finsetLaw ν J) := by
  have := hν #J (fun i ↦ (J.equivFin.symm i : T))
    (Subtype.val_injective.comp J.equivFin.symm.injective)
  rw [finsetLaw]
  infer_instance

/-- By (K1), `finsetLaw ν J` is the law of the times of `J` listed in any order `φ`. -/
private theorem finsetLaw_eq
    (hν : ∀ k (t : Fin k → T), Function.Injective t → IsProbabilityMeasure (ν k t))
    (hK1 : ∀ k (t : Fin k → T), Function.Injective t → ∀ (σ : Equiv.Perm (Fin k))
      (F : Fin k → Set E), (∀ i, MeasurableSet (F i)) →
        ν k (t ∘ σ) (Set.univ.pi F) = ν k t (Set.univ.pi (F ∘ σ.symm)))
    {J : Finset T} {k : ℕ} (φ : Fin k ≃ J) :
    finsetLaw ν J = (ν k fun i ↦ (φ i : T)).map fun x j ↦ x (φ.symm j) := by
  have hk : k = #J := by simpa using Fintype.card_congr φ
  subst hk
  have hφ : (fun i ↦ (φ i : T)) =
      (fun i ↦ (J.equivFin.symm i : T)) ∘ (φ.trans J.equivFin) := by
    funext i
    simp
  rw [hφ, map_comp_perm ν hν hK1 (t := fun i ↦ (J.equivFin.symm i : T))
      (Subtype.val_injective.comp J.equivFin.symm.injective),
    Measure.map_map (measurable_precomp φ.symm) (measurable_precomp (φ.trans J.equivFin)),
    finsetLaw]
  congr 1
  funext x j
  simp

/-- By (K1) and (K2), the laws `finsetLaw ν J` form a projective family. -/
private theorem isProjectiveMeasureFamily_finsetLaw
    (hν : ∀ k (t : Fin k → T), Function.Injective t → IsProbabilityMeasure (ν k t))
    (hK1 : ∀ k (t : Fin k → T), Function.Injective t → ∀ (σ : Equiv.Perm (Fin k))
      (F : Fin k → Set E), (∀ i, MeasurableSet (F i)) →
        ν k (t ∘ σ) (Set.univ.pi F) = ν k t (Set.univ.pi (F ∘ σ.symm)))
    (hK2 : ∀ k m (t : Fin (k + m) → T), Function.Injective t →
      ∀ F : Fin k → Set E, (∀ i, MeasurableSet (F i)) →
        ν k (t ∘ Fin.castAdd m) (Set.univ.pi F) =
          ν (k + m) t (Set.univ.pi (Fin.append F fun _ ↦ Set.univ))) :
    IsProjectiveMeasureFamily (α := fun _ : T ↦ E) (finsetLaw ν) := by
  intro I J hJI
  classical
  -- List the times of `I` with those of `J` first.
  obtain ⟨t, ht_def⟩ : ∃ t : Fin (#J + #(I \ J)) → T,
      t = Fin.append (fun i ↦ (J.equivFin.symm i : T)) fun i ↦ ((I \ J).equivFin.symm i : T) :=
    ⟨_, rfl⟩
  have ht : Function.Injective t := by
    rw [ht_def, Fin.append_injective_iff]
    refine ⟨Subtype.val_injective.comp J.equivFin.symm.injective,
      Subtype.val_injective.comp (I \ J).equivFin.symm.injective, fun i j h ↦ ?_⟩
    have hj := ((I \ J).equivFin.symm j).2
    rw [← h, Finset.mem_sdiff] at hj
    exact hj.2 (J.equivFin.symm i).2
  have hmem (l : Fin (#J + #(I \ J))) : t l ∈ I := by
    rw [ht_def]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) l
    · rw [Fin.append_left]
      exact hJI (J.equivFin.symm i).2
    · rw [Fin.append_right]
      exact (Finset.mem_sdiff.1 ((I \ J).equivFin.symm i).2).1
  have hbij : Function.Bijective fun l ↦ (⟨t l, hmem l⟩ : I) := by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b h ↦ ht (congrArg Subtype.val h), ?_⟩
    rw [Fintype.card_fin, Fintype.card_coe, add_comm, Finset.card_sdiff_add_card_eq_card hJI]
  let φ : Fin (#J + #(I \ J)) ≃ I := Equiv.ofBijective _ hbij
  have hφ (j : J) : φ.symm ⟨j, hJI j.2⟩ = Fin.castAdd _ (J.equivFin j) := by
    rw [Equiv.symm_apply_eq]
    apply Subtype.ext
    simp [φ, ht_def]
  have htJ : (fun i ↦ (J.equivFin.symm i : T)) = t ∘ Fin.castAdd #(I \ J) := by
    funext i
    simp [ht_def]
  have hφt : (fun l ↦ (φ l : T)) = t := rfl
  rw [finsetLaw_eq ν hν hK1 φ, hφt,
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : T ↦ E) hJI)
      (measurable_precomp φ.symm), finsetLaw, htJ, map_comp_castAdd ν hν hK2 ht,
    Measure.map_map (measurable_precomp J.equivFin) (measurable_precomp (Fin.castAdd _))]
  congr 1
  funext x j
  simp only [Function.comp_apply, Finset.restrict₂_def, hφ]

end Consistent

/-- **Kolmogorov's extension theorem** (Øksendal, Theorem 2.1.5, for distinct times). For all
distinct times `t₁, …, t_k` of `T` let `ν_{t₁,…,t_k}` be a probability measure on `(ℝⁿ)^k`,
such that (K1) `ν_{t_{σ(1)},…,t_{σ(k)}}(F₁ × ⋯ × F_k) = ν_{t₁,…,t_k}(F_{σ⁻¹(1)} × ⋯ × F_{σ⁻¹(k)})`
for every permutation `σ`, and (K2)
`ν_{t₁,…,t_k}(F₁ × ⋯ × F_k) = ν_{t₁,…,t_{k+m}}(F₁ × ⋯ × F_k × ℝⁿ × ⋯ × ℝⁿ)`, for Borel sets `Fᵢ`.
Then some probability space carries a process `X` with measurable values such that
`ν_{t₁,…,t_k}(F₁ × ⋯ × F_k) = P[X_{t₁} ∈ F₁, …, X_{t_k} ∈ F_k]` for all distinct times and all
Borel sets. The process is the coordinate process on `T → ℝⁿ`, under the projective limit of the
laws `ν` of the finite sets of times. -/
theorem exists_process_of_consistent.{u} {T : Type u} {n : ℕ}
    (ν : ∀ k : ℕ, (Fin k → T) → Measure (Fin k → EuclideanSpace ℝ (Fin n)))
    (hν : ∀ k (t : Fin k → T), Function.Injective t → IsProbabilityMeasure (ν k t))
    (hK1 : ∀ k (t : Fin k → T), Function.Injective t → ∀ (σ : Equiv.Perm (Fin k))
      (F : Fin k → Set (EuclideanSpace ℝ (Fin n))), (∀ i, MeasurableSet (F i)) →
        ν k (t ∘ σ) (Set.univ.pi F) = ν k t (Set.univ.pi (F ∘ σ.symm)))
    (hK2 : ∀ k m (t : Fin (k + m) → T), Function.Injective t →
      ∀ F : Fin k → Set (EuclideanSpace ℝ (Fin n)), (∀ i, MeasurableSet (F i)) →
        ν k (t ∘ Fin.castAdd m) (Set.univ.pi F) =
          ν (k + m) t (Set.univ.pi (Fin.append F fun _ ↦ Set.univ))) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : T → Ω → EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧
        ∀ k (t : Fin k → T), Function.Injective t →
          ∀ F : Fin k → Set (EuclideanSpace ℝ (Fin n)), (∀ i, MeasurableSet (F i)) →
            ν k t (Set.univ.pi F) = P {ω | ∀ i, X (t i) ω ∈ F i} := by
  have := isProbabilityMeasure_finsetLaw ν hν
  obtain ⟨μ, hμ1, hμ⟩ := exists_isProjectiveLimit (X := fun _ : T ↦ EuclideanSpace ℝ (Fin n))
    (finsetLaw ν) (isProjectiveMeasureFamily_finsetLaw ν hν hK1 hK2)
  refine ⟨T → EuclideanSpace ℝ (Fin n), inferInstance, μ, fun t ω ↦ ω t, hμ1,
    fun t ↦ measurable_pi_apply t, fun k t ht F hF ↦ ?_⟩
  classical
  -- The event is the cylinder over the set `J` of the times `t i`.
  let J : Finset T := Finset.univ.image t
  have hbij : Function.Bijective fun i ↦
      (⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩ : J) := by
    refine ⟨fun a b h ↦ ht (congrArg Subtype.val h), fun j ↦ ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 j.2
    exact ⟨i, Subtype.ext hi⟩
  let φ : Fin k ≃ J := Equiv.ofBijective _ hbij
  let S : Set (∀ _ : J, EuclideanSpace ℝ (Fin n)) := (fun y i ↦ y (φ i)) ⁻¹' Set.univ.pi F
  have mS : MeasurableSet S := measurable_precomp φ (MeasurableSet.univ_pi hF)
  have hcyl : {ω : T → EuclideanSpace ℝ (Fin n) | ∀ i, ω (t i) ∈ F i} = cylinder J S := by
    ext ω
    simp [S, φ]
  have hφt : (fun i ↦ (φ i : T)) = t := rfl
  rw [hcyl, hμ.measure_cylinder J mS, finsetLaw_eq ν hν hK1 φ, hφt,
    Measure.map_apply (measurable_precomp φ.symm) mS]
  congr 1
  ext x
  simp [S]

end AnalysisBase.Stochastic
