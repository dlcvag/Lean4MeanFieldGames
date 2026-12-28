/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Kolmogorov's extension theorem

Target statements for `AnalysisBase.Stochastic.KolmogorovExtension`, from Øksendal, *Stochastic
Differential Equations*, Theorem 2.1.5, p. 11.

The book gives, for all times `t₁, …, t_k` of a parameter set `T`, probability measures
`ν_{t₁,…,t_k}` on `ℝ^{nk}`, consistent under permutations of the times (K1) and under adding times
(K2), and concludes that some process has them as its finite-dimensional distributions. Read
literally, with repeated times allowed, the conclusion fails: `ν_{t,t} = N(0, 1) ⊗ N(0, 1)` is
consistent, but `P[X_t ≥ 0, X_t ≥ 0] = 1/2 ≠ 1/4`. The targets take distinct times, as Kolmogorov's
theorem is usually stated (finding `OKS-KOLMOGOROV-DISTINCT-TIMES` of
`paper_registry/Oksendal2003.toml`).

* `AnalysisBase.Stochastic.exists_isProjectiveLimit`: the theorem for projective families of
  measures on the finite subproducts of standard Borel spaces, over any index type.
* `AnalysisBase.Stochastic.exists_process_of_consistent`: Theorem 2.1.5, for distinct times.
-/

open MeasureTheory

namespace AnalysisBase.Stochastic

/-- **Kolmogorov's extension theorem for projective families.** Over any index type `ι`, a
projective family of probability measures on the finite subproducts of standard Borel spaces is the
family of finite-dimensional marginals of a probability measure on the whole product, with its
product σ-algebra. -/
theorem exists_isProjectiveLimit {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (P : ∀ I : Finset ι, Measure (∀ i : I, X i))
    [∀ I, IsProbabilityMeasure (P I)] (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (∀ i, X i), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P := by
  sorry

/-- **Kolmogorov's extension theorem** (Øksendal, Theorem 2.1.5, for distinct times). For all
distinct times `t₁, …, t_k` of `T` let `ν_{t₁,…,t_k}` be a probability measure on `(ℝⁿ)^k`,
such that (K1) `ν_{t_{σ(1)},…,t_{σ(k)}}(F₁ × ⋯ × F_k) = ν_{t₁,…,t_k}(F_{σ⁻¹(1)} × ⋯ × F_{σ⁻¹(k)})`
for every permutation `σ`, and (K2)
`ν_{t₁,…,t_k}(F₁ × ⋯ × F_k) = ν_{t₁,…,t_{k+m}}(F₁ × ⋯ × F_k × ℝⁿ × ⋯ × ℝⁿ)`, for Borel sets `Fᵢ`.
Then some probability space carries a process `X` with measurable values such that
`ν_{t₁,…,t_k}(F₁ × ⋯ × F_k) = P[X_{t₁} ∈ F₁, …, X_{t_k} ∈ F_k]` for all distinct times and all
Borel sets. -/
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
  sorry

end AnalysisBase.Stochastic
