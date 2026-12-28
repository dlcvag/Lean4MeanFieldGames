/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.LinearFilteringMultidimUniqueness

/-! # The equations of the multidimensional Kalman–Bucy filter

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 6.3.1. In the
multidimensional linear filtering problem let `X̂_t^i` be the projection of `X_t^i` onto the closed
span `L(Z, t)` of `1` and the coordinates `Z_s^k`, `s ≤ t`, and let
`S(t) = E[(X_t - X̂_t) (X_t - X̂_t)ᵀ]` and `K = S Gᵀ (D Dᵀ)⁻¹`. This file proves the filter equation
(6.3.3), `X̂_t = W_t` with
`W_t = E[X_0] + ∫_0^t (F - K G) X̂ ds + ∫_0^t K dZ`, and the Riccati equation (6.3.4) for `S`.

The book states the theorem without proof. The proof here is shorter than the one-dimensional one
(`AnalysisBase.Stochastic.KalmanBucyFilter`), and doesn't use the innovation process:

1. `W_t ∈ L(Z, t)`, since a variable orthogonal to `1` and to the `Z_s^k`, `s ≤ t`, is orthogonal to
   the integrals in `W_t`.
2. `X - W` satisfies `d(X - W) = (F - K G) (X - X̂) dt + C dU - K D dV`, and `X - X̂` is orthogonal
   to `L(Z, t)`. So the product rule gives, for `Δ = X̂ - W` and `s ≤ t`,
   `E[Δ_t^i Z_s^k] = E[(X - W)_s^i Z_s^k] = ∫_0^s ∑_j G_kj E[X^j Δ^i] dq`: the term
   `-K D Dᵀ = -S Gᵀ` from the noises cancels the covariance of `X - X̂` with `G X`.
3. `Δ = 0`, by uniqueness in the span of the observations
   (`ae_eq_zero_of_integral_mul_observation_eq` in
   `AnalysisBase.Stochastic.LinearFilteringMultidimUniqueness`).
4. The product rule for the components of `X - X̂ = X - W` gives
   `S(t) = S(0) + ∫_0^t ((F - K G) S + S (F - K G)ᵀ + C Cᵀ + (K D) (K D)ᵀ) ds`, which is (6.3.4).

## Main results

In the namespace `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim`:

* `estimate_ae_eq_of_isFilteringEstimateMultidim`: the filter equation (6.3.3).
* `errorCovariance_eq_of_isFilteringEstimateMultidim`: the Riccati equation (6.3.4) in integral
  form. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Matrix

namespace AnalysisBase.Stochastic

/-! ### Coefficients of the two noises joined into one -/

section Append

variable {p r : ℕ} {a : ℝ≥0 → Fin p → ℝ} {b : ℝ≥0 → Fin r → ℝ}

/-- If the components of `a` and of `b` are measurable, those of `(a, b)` are. -/
private lemma measurable_append (ha : ∀ j, Measurable fun s ↦ a s j)
    (hb : ∀ l, Measurable fun s ↦ b s l) (c : Fin (p + r)) :
    Measurable fun s ↦ Fin.append (a s) (b s) c := by
  refine Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) c
  · simpa only [Fin.append_left] using ha j
  · simpa only [Fin.append_right] using hb l

/-- If the components of `a` and of `b` are in `L²[0, T]`, those of `(a, b)` are. -/
private lemma memLp_append {T : ℝ≥0} (ha : ∀ j, MemLp (fun s ↦ a s j) 2 (timeVolume 0 T))
    (hb : ∀ l, MemLp (fun s ↦ b s l) 2 (timeVolume 0 T)) (c : Fin (p + r)) :
    MemLp (fun s ↦ Fin.append (a s) (b s) c) 2 (timeVolume 0 T) := by
  refine Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) c
  · simpa only [Fin.append_left] using ha j
  · simpa only [Fin.append_right] using hb l

/-- `(a, b) · (a', b') = a · a' + b · b'`. -/
private lemma sum_append_mul_append (a a' : Fin p → ℝ) (b b' : Fin r → ℝ) :
    ∑ c, Fin.append a b c * Fin.append a' b' c = ∑ j, a j * a' j + ∑ l, b l * b' l := by
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

end Append

/-- The vector `(U, V)` of the noises of the system and of the observations. -/
private noncomputable abbrev noisePair {Ω : Type*} {p r : ℕ}
    (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin p)) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (p + r)) :=
  fun t ω ↦ WithLp.toLp 2 (Fin.append (U t ω).ofLp (V t ω).ofLp)

/-- The integral of `(a, b)` against `(U, V)` is the sum of those of `a` against `U` and of `b`
against `V`. -/
private lemma sum_itoIntegral_append {Ω : Type*} {mΩ : MeasurableSpace Ω} {p r : ℕ}
    (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin p)) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r))
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (t : ℝ≥0) (a : ℝ≥0 → Fin p → ℝ)
    (b : ℝ≥0 → Fin r → ℝ) (ω : Ω) :
    ∑ c, itoIntegral (fun s ω ↦ noisePair U V s ω c) ℱ P 0 t
        (fun s _ ↦ Fin.append (a s) (b s) c) ω =
      ∑ j, itoIntegral (fun s ω ↦ U s ω j) ℱ P 0 t (fun s _ ↦ a s j) ω +
        ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun s _ ↦ b s l) ω := by
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The time integral of a process that is square integrable on `[0, t] × Ω` is in `L²(P)`. -/
private lemma memLp_timeIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℝ≥0 → Ω → ℝ} (hum : Measurable (Function.uncurry u)) {t : ℝ≥0}
    (hu : MemLp (Function.uncurry u) 2 ((timeVolume 0 t).prod P)) :
    MemLp (fun ω ↦ ∫ s, u s ω ∂(timeVolume 0 t)) 2 P := by
  simpa only [one_mul] using memLp_integral_mul_timeVolume hum hu (H := fun _ ↦ 1)
    measurable_const (M := 1) fun s _ ↦ by simp

/-- `E[(∑_j a_j Y^j) ξ] = ∑_j a_j E[Y^j ξ]`. -/
private lemma integral_sum_mul_mul {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : Ω → ℝ} {a : ι → ℝ} {Y : Ω → ι → ℝ}
    (hi : ∀ j, Integrable (fun ω ↦ Y ω j * ξ ω) P) :
    ∫ ω, (∑ j, a j * Y ω j) * ξ ω ∂P = ∑ j, a j * ∫ ω, Y ω j * ξ ω ∂P := by
  have h1 : ∀ ω, (∑ j, a j * Y ω j) * ξ ω = ∑ j, a j * (Y ω j * ξ ω) := fun ω ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [h1]
  rw [integral_finsetSum _ fun j _ ↦ (hi j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- A finite sum of functions that are measurable for `m₀` up to null sets is measurable for `m₀` up
to a null set. -/
private lemma aestronglyMeasurable_sum_of_forall {Ω ι : Type*} [Fintype ι]
    {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : ι → Ω → ℝ}
    (hf : ∀ j, AEStronglyMeasurable[m₀] (f j) P) :
    AEStronglyMeasurable[m₀] (fun ω ↦ ∑ j, f j ω) P := by
  classical
  have h1 : ∀ s : Finset ι, AEStronglyMeasurable[m₀] (fun ω ↦ ∑ j ∈ s, f j ω) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using aestronglyMeasurable_const
    | insert a s ha ih =>
      have e : (fun ω ↦ ∑ j ∈ insert a s, f j ω) = f a + fun ω ↦ ∑ j ∈ s, f j ω :=
        funext fun ω ↦ Finset.sum_insert ha
      rw [e]
      exact (hf a).add ih
  exact h1 _

/-- The entries of a measurable, locally bounded matrix function are integrable on `[0, T]`. -/
private lemma integrable_entry {l m : Type*} {A : ℝ≥0 → Matrix l m ℝ}
    (hA : IsBoundedMeasurableMatrix A) (i : l) (j : m) (T : ℝ≥0) :
    Integrable (fun s ↦ A s i j) (timeVolume 0 T) := by
  obtain ⟨M, hM⟩ := hA.bounded T
  exact (memLp_two_timeVolume_of_abs_le (hA.measurable i j) fun s hs ↦
    hM s hs i j).integrable one_le_two

/-! ### The right side of the filter equation, and the drift of the error -/

/-- The right side of the filter equation (6.3.3) with a gain `K`:
`W_t = E[X_0] + ∫_0^t (F - K G) X̂ ds + ∫_0^t K dZ`, where
`∫_0^t K dZ = ∫_0^t K G X ds + ∫_0^t K D dV`. -/
private noncomputable def filterProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m r : ℕ}
    (X Xhat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r))
    (F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ) (G : ℝ≥0 → Matrix (Fin m) (Fin n) ℝ)
    (D : ℝ≥0 → Matrix (Fin m) (Fin r) ℝ) (K : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (i : Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ ω', X 0 ω' i ∂P + ∫ s, ∑ j, (F s - K s * G s) i j * Xhat s ω j ∂(timeVolume 0 t) +
    (∫ s, ∑ j, (K s * G s) i j * X s ω j ∂(timeVolume 0 t) +
      ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun s _ ↦ (K s * D s) i l) ω)

/-- The drift `∑_j (F - K G)_ij (X^j - X̂^j)` of the error. -/
private def errorDrift {Ω : Type*} {n m : ℕ} (X Xhat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ) (G : ℝ≥0 → Matrix (Fin m) (Fin n) ℝ)
    (K : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j, (F s - K s * G s) i j * (X s ω j - Xhat s ω j)

/-- The coefficient `(C_i, -(K D)_i)` of the noises `(U, V)` in the equation of the error. -/
private def errorNoise {n m p r : ℕ} (C : ℝ≥0 → Matrix (Fin n) (Fin p) ℝ)
    (D : ℝ≥0 → Matrix (Fin m) (Fin r) ℝ) (K : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ) (i : Fin n)
    (s : ℝ≥0) : Fin (p + r) → ℝ :=
  Fin.append (C s i) fun l ↦ -(K s * D s) i l

namespace IsLinearFilteringProblemMultidim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n m p r : ℕ} {X Xhat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin p)}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)} {F S : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
  {C : ℝ≥0 → Matrix (Fin n) (Fin p) ℝ} {G : ℝ≥0 → Matrix (Fin m) (Fin n) ℝ}
  {D : ℝ≥0 → Matrix (Fin m) (Fin r) ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {K : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ}

/-- The coordinates of the error `X - X̂` are square integrable. -/
private lemma memLp_error (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (t : ℝ≥0) (i : Fin n) :
    MemLp (fun ω ↦ X t ω i - Xhat t ω i) 2 P :=
  (h.memLp_state t i).sub (hXh.memLp t i)

omit [IsProbabilityMeasure P] in
/-- The drift of the error is jointly measurable. -/
private lemma measurable_errorDrift (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (hK : IsBoundedMeasurableMatrix K)
    (i : Fin n) : Measurable (Function.uncurry (errorDrift X Xhat F G K i)) :=
  measurable_uncurry_sum_mul (Y := fun s ω j ↦ X s ω j - Xhat s ω j)
    ((h.isBoundedMeasurableMatrix_F.sub (hK.mul h.isBoundedMeasurableMatrix_G)).measurable i)
    fun j ↦ (h.measurable_uncurry_state_coord j).sub (hXh.measurable_uncurry_coord j)

/-- The drift of the error is square integrable on `[0, T] × Ω`. -/
private lemma memLp_uncurry_errorDrift (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (hK : IsBoundedMeasurableMatrix K) (T : ℝ≥0)
    (i : Fin n) :
    MemLp (Function.uncurry (errorDrift X Xhat F G K i)) 2 ((timeVolume 0 T).prod P) := by
  have hA := h.isBoundedMeasurableMatrix_F.sub (hK.mul h.isBoundedMeasurableMatrix_G)
  obtain ⟨M, hM⟩ := hA.bounded T
  exact memLp_uncurry_sum_mul (Y := fun s ω j ↦ X s ω j - Xhat s ω j) (hA.measurable i)
    (fun s hs ↦ hM s hs i) fun j ↦
      (h.memLp_uncurry_state T j).sub (h.memLp_uncurry_estimate hXh T j)

omit [IsProbabilityMeasure P] in
/-- The drift of the error is adapted, up to null sets. -/
private lemma aestronglyMeasurable_errorDrift
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (i : Fin n) (s : ℝ≥0) :
    AEStronglyMeasurable[ℱ s] (errorDrift X Xhat F G K i s) P := by
  have h1 : ∀ j, AEStronglyMeasurable[ℱ s]
      (fun ω ↦ (F s - K s * G s) i j * (X s ω j - Xhat s ω j)) P := fun j ↦
    ((h.aestronglyMeasurable_state s j).sub (h.aestronglyMeasurable_estimate hXh s j)).const_mul _
  exact aestronglyMeasurable_sum_of_forall h1

/-- `E[ξ ∑_j (F - K G)_ij (X^j - X̂^j)] = 0` if `ξ` is orthogonal to the error. -/
private lemma integral_mul_errorDrift_eq_zero
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (i : Fin n) {s : ℝ≥0} {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 P) (h0 : ∀ j, ∫ ω, ξ ω * (X s ω j - Xhat s ω j) ∂P = 0) :
    ∫ ω, ξ ω * errorDrift X Xhat F G K i s ω ∂P = 0 := by
  simp only [errorDrift]
  rw [integral_mul_sum_mul (Y := fun ω j ↦ X s ω j - Xhat s ω j) fun j ↦
    hξ.integrable_mul (h.memLp_error hXh s j)]
  simp only [h0, mul_zero, Finset.sum_const_zero]

omit [IsProbabilityMeasure P] in
/-- The coefficients of the noises in the equation of the error are measurable. -/
private lemma measurable_errorNoise (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hK : IsBoundedMeasurableMatrix K) (i : Fin n) (c : Fin (p + r)) :
    Measurable fun s ↦ errorNoise C D K i s c :=
  measurable_append (a := fun s ↦ C s i) (b := fun s l ↦ -(K s * D s) i l) (h.measurable_C i)
    (fun l ↦ ((hK.mul h.isBoundedMeasurableMatrix_D).measurable i l).neg) c

omit [IsProbabilityMeasure P] in
/-- The coefficients of the noises in the equation of the error are in `L²[0, T]`. -/
private lemma memLp_errorNoise (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hK : IsBoundedMeasurableMatrix K) (T : ℝ≥0) (i : Fin n) (c : Fin (p + r)) :
    MemLp (fun s ↦ errorNoise C D K i s c) 2 (timeVolume 0 T) := by
  have hKD := hK.mul h.isBoundedMeasurableMatrix_D
  obtain ⟨M, hM⟩ := h.isBoundedMeasurableMatrix_C.bounded T
  obtain ⟨N, hN⟩ := hKD.bounded T
  refine memLp_append (a := fun s ↦ C s i) (b := fun s l ↦ -(K s * D s) i l) (fun j ↦ ?_)
    (fun l ↦ ?_) c
  · exact memLp_two_timeVolume_of_abs_le (h.measurable_C i j) fun s hs ↦ hM s hs i j
  · exact (memLp_two_timeVolume_of_abs_le (hKD.measurable i l) fun s hs ↦ hN s hs i l).neg

/-- The initial value `X_0 - E[X_0]` of the error is square integrable. -/
private lemma memLp_initial_error (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (i : Fin n) : MemLp (fun ω ↦ X 0 ω i - ∫ ω', X 0 ω' i ∂P) 2 P :=
  (h.memLp_state 0 i).sub (memLp_const _)

omit [IsProbabilityMeasure P] in
/-- The initial value `X_0 - E[X_0]` of the error is `ℱ_0`-measurable, up to a null set. -/
private lemma aestronglyMeasurable_initial_error
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P) (i : Fin n) :
    AEStronglyMeasurable[ℱ 0] (fun ω ↦ X 0 ω i - ∫ ω', X 0 ω' i ∂P) P :=
  (h.aestronglyMeasurable_state 0 i).sub aestronglyMeasurable_const

/-! ### `W_t` lies in `L(Z, t)`, and the equation of `X - W` -/

/-- The integrals `∫_0^t (F - K G) X̂ ds` and `∫_0^t K dZ` of the filter equation are square
integrable. -/
private lemma memLp_filterProcess_parts
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (hK : IsBoundedMeasurableMatrix K) (i : Fin n)
    (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s, ∑ j, (F s - K s * G s) i j * Xhat s ω j ∂(timeVolume 0 t)) 2 P ∧
      MemLp (fun ω ↦ ∫ s, ∑ j, (K s * G s) i j * X s ω j ∂(timeVolume 0 t) +
        ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun s _ ↦ (K s * D s) i l) ω) 2 P := by
  have hKG := hK.mul h.isBoundedMeasurableMatrix_G
  have hA := h.isBoundedMeasurableMatrix_F.sub hKG
  obtain ⟨M, hM⟩ := hA.bounded t
  obtain ⟨N, hN⟩ := hKG.bounded t
  have h1 := memLp_timeIntegral (P := P) (t := t)
    (measurable_uncurry_sum_mul (Y := fun s ω j ↦ Xhat s ω j) (hA.measurable i)
      hXh.measurable_uncurry_coord)
    (memLp_uncurry_sum_mul (hA.measurable i) (fun s hs ↦ hM s hs i)
      (h.memLp_uncurry_estimate hXh t))
  have h2 := memLp_timeIntegral (P := P) (t := t)
    (measurable_uncurry_sum_mul (Y := fun s ω j ↦ X s ω j) (hKG.measurable i)
      h.measurable_uncurry_state_coord)
    (memLp_uncurry_sum_mul (hKG.measurable i) (fun s hs ↦ hN s hs i) (h.memLp_uncurry_state t))
  exact ⟨h1, h2.add (memLp_sum_itoIntegral V ℱ P t fun s l ↦ (K s * D s) i l)⟩

/-- The right side of the filter equation is square integrable. -/
private lemma memLp_filterProcess (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (hK : IsBoundedMeasurableMatrix K) (i : Fin n)
    (t : ℝ≥0) : MemLp (filterProcess X Xhat V F G D K ℱ P i t) 2 P := by
  obtain ⟨h1, h2⟩ := h.memLp_filterProcess_parts hXh hK i t
  exact ((memLp_const (∫ ω', X 0 ω' i ∂P)).add h1).add h2

/-- **The right side of the filter equation lies in `L(Z, t)`.** -/
private lemma toLp_filterProcess_mem (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (hK : IsBoundedMeasurableMatrix K) (i : Fin n)
    (t : ℝ≥0) : (h.memLp_filterProcess hXh hK i t).toLp (filterProcess X Xhat V F G D K ℱ P i t) ∈
      observationSpan Z P t := by
  have hA := h.isBoundedMeasurableMatrix_F.sub (hK.mul h.isBoundedMeasurableMatrix_G)
  obtain ⟨M, hM⟩ := hA.bounded t
  obtain ⟨h1, h2⟩ := h.memLp_filterProcess_parts hXh hK i t
  refine (mem_affineClosedSpan_iff fun a : Iic t × Fin m ↦ h.memLp_observation a.1 a.2).2
    fun ξ hξ1 hξ ↦ ?_
  have hξ' : ∀ s ≤ t, ∀ k, ∫ ω, ξ ω * Z s ω k ∂P = 0 := fun s hs k ↦ hξ (⟨s, hs⟩, k)
  have e1 := h.integral_mul_timeIntegral_estimate_eq_zero hXh hξ1 hξ'
    (a := fun s j ↦ (F s - K s * G s) i j) (hA.measurable i) fun s hs ↦ hM s hs i
  have e2 := h.integral_mul_observationIntegral_eq_zero hξ' hK i
  have i1 : Integrable (fun ω ↦ ξ ω * ∫ ω', X 0 ω' i ∂P) P :=
    ((Lp.memLp ξ).integrable one_le_two).mul_const _
  have i2 : Integrable (fun ω ↦ ξ ω *
      ∫ s, ∑ j, (F s - K s * G s) i j * Xhat s ω j ∂(timeVolume 0 t)) P :=
    (Lp.memLp ξ).integrable_mul h1
  have i3 : Integrable (fun ω ↦ ξ ω * (∫ s, ∑ j, (K s * G s) i j * X s ω j ∂(timeVolume 0 t) +
      ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun s _ ↦ (K s * D s) i l) ω)) P :=
    (Lp.memLp ξ).integrable_mul h2
  have i12 : Integrable (fun ω ↦ ξ ω * ∫ ω', X 0 ω' i ∂P + ξ ω *
      ∫ s, ∑ j, (F s - K s * G s) i j * Xhat s ω j ∂(timeVolume 0 t)) P := i1.add i2
  calc ∫ ω, ξ ω * ((h.memLp_filterProcess hXh hK i t).toLp _ : Ω → ℝ) ω ∂P
      = ∫ ω, (ξ ω * ∫ ω', X 0 ω' i ∂P + ξ ω *
          ∫ s, ∑ j, (F s - K s * G s) i j * Xhat s ω j ∂(timeVolume 0 t) +
            ξ ω * (∫ s, ∑ j, (K s * G s) i j * X s ω j ∂(timeVolume 0 t) +
              ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun s _ ↦ (K s * D s) i l) ω)) ∂P := by
        refine integral_congr_ae ((h.memLp_filterProcess hXh hK i t).coeFn_toLp.mono fun ω hω ↦ ?_)
        simp only [hω, filterProcess]
        ring
    _ = 0 := by
        rw [integral_add i12 i3, integral_add i1 i2, e1, e2, integral_mul_const, hξ1, zero_mul,
          add_zero, add_zero]

/-- **The equation of `X - W`**: almost surely
`X_t^i - W_t^i = (X_0^i - E[X_0^i]) + ∫_0^t ∑_j (F - K G)_ij (X^j - X̂^j) ds + ∑_j ∫_0^t C_ij dU^j
- ∑_l ∫_0^t (K D)_il dV^l`. -/
private lemma state_sub_filterProcess_ae_eq
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (hK : IsBoundedMeasurableMatrix K) (i : Fin n)
    (t : ℝ≥0) : (fun ω ↦ X t ω i - filterProcess X Xhat V F G D K ℱ P i t ω) =ᵐ[P] fun ω ↦
      X 0 ω i - ∫ ω', X 0 ω' i ∂P + ∫ s, errorDrift X Xhat F G K i s ω ∂(timeVolume 0 t) +
        ∑ c, itoIntegral (fun s ω ↦ noisePair U V s ω c) ℱ P 0 t
          (fun s _ ↦ errorNoise C D K i s c) ω := by
  have hKG := hK.mul h.isBoundedMeasurableMatrix_G
  have hKD := hK.mul h.isBoundedMeasurableMatrix_D
  have hA := h.isBoundedMeasurableMatrix_F.sub hKG
  obtain ⟨M, hM⟩ := hA.bounded t
  obtain ⟨N, hN⟩ := hKG.bounded t
  obtain ⟨R, hR⟩ := hKD.bounded t
  -- the time integrals are integrals of integrable functions, for almost every `ω`
  have i1 : ∀ᵐ ω ∂P, Integrable (fun s ↦ ∑ j, F s i j * X s ω j) (timeVolume 0 t) :=
    ((h.memLp_uncurry_drift_state t i).integrable one_le_two).prod_left_ae
  have i2 : ∀ᵐ ω ∂P, Integrable (fun s ↦ ∑ j, (F s - K s * G s) i j * Xhat s ω j)
      (timeVolume 0 t) :=
    ((memLp_uncurry_sum_mul (P := P) (Y := fun s ω j ↦ Xhat s ω j) (hA.measurable i)
      (fun s hs ↦ hM s hs i) (h.memLp_uncurry_estimate hXh t)).integrable one_le_two).prod_left_ae
  have i3 : ∀ᵐ ω ∂P, Integrable (fun s ↦ ∑ j, (K s * G s) i j * X s ω j) (timeVolume 0 t) :=
    ((memLp_uncurry_sum_mul (P := P) (Y := fun s ω j ↦ X s ω j) (hKG.measurable i)
      (fun s hs ↦ hN s hs i) (h.memLp_uncurry_state t)).integrable one_le_two).prod_left_ae
  have hneg : ∀ᵐ ω ∂P, ∀ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t
      (fun s _ ↦ -(K s * D s) i l) ω =
        -itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun s _ ↦ (K s * D s) i l) ω :=
    ae_all_iff.2 fun l ↦ by
      rw [itoIntegral_neg_deterministic
        (h.isFilteredPreBrownianMotion_V.isFilteredPreBrownianReal_coord l) (hKD.measurable i l)
        (memLp_two_timeVolume_of_abs_le (hKD.measurable i l) fun s hs ↦ hR s hs i l)]
      exact Lp.coeFn_neg _
  filter_upwards [h.state_ae_eq t i, i1, i2, i3, hneg] with ω h1 h2 h3 h4 h5
  have h23 : Integrable (fun s ↦ ∑ j, F s i j * X s ω j -
      ∑ j, (F s - K s * G s) i j * Xhat s ω j) (timeVolume 0 t) := h2.sub h3
  have e : ∫ s, errorDrift X Xhat F G K i s ω ∂(timeVolume 0 t) =
      ∫ s, ∑ j, F s i j * X s ω j ∂(timeVolume 0 t) -
        ∫ s, ∑ j, (F s - K s * G s) i j * Xhat s ω j ∂(timeVolume 0 t) -
          ∫ s, ∑ j, (K s * G s) i j * X s ω j ∂(timeVolume 0 t) := by
    rw [← integral_sub h2 h3, ← integral_sub h23 h4]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [errorDrift, ← Finset.sum_sub_distrib, Matrix.sub_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have e' : ∑ c, itoIntegral (fun s ω ↦ noisePair U V s ω c) ℱ P 0 t
      (fun s _ ↦ errorNoise C D K i s c) ω =
        ∑ j, itoIntegral (fun s ω ↦ U s ω j) ℱ P 0 t (fun s _ ↦ C s i j) ω -
          ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t (fun s _ ↦ (K s * D s) i l) ω := by
    refine (sum_itoIntegral_append U V ℱ P t (fun s ↦ C s i) (fun s l ↦ -(K s * D s) i l)
      ω).trans ?_
    simp only [h5, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [h1, e, e', filterProcess]
  ring

/-! ### `W` is the estimate -/

/-- `E[X^j Δ^i] = E[X^j (X^i - W^i)] - S_ij` for `Δ = X̂ - W`. -/
private lemma integral_state_mul_sub_filterProcess
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P)
    (hS : ∀ t i j, S t i j = ∫ ω, (X t ω i - Xhat t ω i) * (X t ω j - Xhat t ω j) ∂P)
    (hK : IsBoundedMeasurableMatrix K) (i j : Fin n) (s : ℝ≥0) :
    ∫ ω, X s ω j * (Xhat s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P =
      ∫ ω, X s ω j * (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P - S s i j := by
  have hX := h.memLp_state s j
  have i1 : Integrable (fun ω ↦
      X s ω j * (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω)) P :=
    hX.integrable_mul ((h.memLp_state s i).sub (h.memLp_filterProcess hXh hK i s))
  have i2 : Integrable (fun ω ↦ X s ω j * (X s ω i - Xhat s ω i)) P :=
    hX.integrable_mul (h.memLp_error hXh s i)
  have e1 : S s i j = ∫ ω, X s ω j * (X s ω i - Xhat s ω i) ∂P := by
    rw [hS, hXh.errorCovariance_eq_integral_error_mul_state h.memLp_state s i j]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)
  rw [e1, ← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  beta_reduce
  ring

/-- `s ↦ E[X_s^j (X_s^i - W_s^i)]` is integrable on `[0, T]`. -/
private lemma integrable_integral_state_mul_sub_filterProcess
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P) (hK : IsBoundedMeasurableMatrix K) (i j : Fin n)
    (T : ℝ≥0) :
    Integrable (fun s ↦ ∫ ω, X s ω j * (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P)
      (timeVolume 0 T) := by
  refine integrable_integral_mul_of_ae_eq_add_integral_add (T := T) (u := fun s ω ↦ X s ω j)
    (v := errorDrift X Xhat F G K i)
    (M := fun t ω ↦ ∑ c, itoIntegral (fun s ω ↦ noisePair U V s ω c) ℱ P 0 t
      (fun s _ ↦ errorNoise C D K i s c) ω)
    (y := fun ω ↦ X 0 ω i - ∫ ω', X 0 ω' i ∂P)
    (Y := fun s ω ↦ X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω)
    (h.measurable_uncurry_state_coord j) (h.memLp_uncurry_state T j)
    (h.memLp_uncurry_errorDrift hXh hK T i) (h.memLp_initial_error i)
    (fun s _ ↦ memLp_sum_itoIntegral (noisePair U V) ℱ P s (errorNoise C D K i))
    (fun s _ ↦ h.state_sub_filterProcess_ae_eq hXh hK i s) ?_
  filter_upwards [(ae_restrict_mem measurableSet_Icc :
    ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 T), s ∈ Icc 0 T)] with s hs
  exact integral_mul_sum_itoIntegral_sub_eq_zero h.brownian hs.2 (h.measurable_errorNoise hK i)
    (h.memLp_errorNoise hK T i) (h.aestronglyMeasurable_state s j) (h.memLp_state s j)

/-- **The covariance of `X - W` with the observations**, for a gain `K` with `K D Dᵀ = S Gᵀ`:
`E[(X_t^i - W_t^i) Z_t^k] = ∫_0^t ∑_j G_kj E[X^j Δ^i] ds` for `Δ = X̂ - W`. -/
private lemma integral_sub_filterProcess_mul_observation
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P)
    (hS : ∀ t i j, S t i j = ∫ ω, (X t ω i - Xhat t ω i) * (X t ω j - Xhat t ω j) ∂P)
    (hK : IsBoundedMeasurableMatrix K) (hKR : ∀ s, K s * (D s * (D s)ᵀ) = S s * (G s)ᵀ)
    (i : Fin n) (k : Fin m) (t : ℝ≥0) :
    ∫ ω, (X t ω i - filterProcess X Xhat V F G D K ℱ P i t ω) * Z t ω k ∂P =
      ∫ s, ∑ j, G s k j *
        ∫ ω, X s ω j * (Xhat s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P
          ∂(timeVolume 0 t) := by
  have hSb := h.isBoundedMeasurableMatrix_errorCovariance hXh hS
  obtain ⟨M, hM⟩ := h.isBoundedMeasurableMatrix_G.bounded t
  obtain ⟨N, hN⟩ := h.isBoundedMeasurableMatrix_D.bounded t
  have hYL : ∀ s, MemLp (fun ω ↦ X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) 2 P :=
    fun s ↦ (h.memLp_state s i).sub (h.memLp_filterProcess hXh hK i s)
  -- the observations, as a process driven by `(U, V)`
  have hobs : ∀ s ≤ t, (fun ω ↦ Z s ω k) =ᵐ[P] fun ω ↦
      0 + ∫ q, ∑ j, G q k j * X q ω j ∂(timeVolume 0 s) +
        ∑ c, itoIntegral (fun s ω ↦ noisePair U V s ω c) ℱ P 0 s
          (fun s _ ↦ Fin.append (fun _ : Fin p ↦ (0 : ℝ)) (D s k) c) ω := fun s _ ↦ by
    have h0 : ∀ᵐ ω ∂P, ∀ j, itoIntegral (fun s ω ↦ U s ω j) ℱ P 0 s (fun _ _ ↦ 0) ω = 0 :=
      ae_all_iff.2 fun j ↦ by
        rw [itoIntegral_fun_zero
          (h.isFilteredPreBrownianMotion_U.isFilteredPreBrownianReal_coord j)]
        exact Lp.coeFn_zero ℝ 2 P
    filter_upwards [h.observation_ae_eq s k, h0] with ω h1 h2
    have e : ∑ c, itoIntegral (fun s ω ↦ noisePair U V s ω c) ℱ P 0 s
        (fun s _ ↦ Fin.append (fun _ : Fin p ↦ (0 : ℝ)) (D s k) c) ω =
          ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 s (fun s _ ↦ D s k l) ω := by
      refine (sum_itoIntegral_append U V ℱ P s (fun _ _ ↦ 0) (fun s ↦ D s k) ω).trans ?_
      simp only [h2, Finset.sum_const_zero, zero_add]
    rw [h1, e, zero_add]
  have hua : ∀ s ≤ t, AEStronglyMeasurable[ℱ s] (fun ω ↦ ∑ j, G s k j * X s ω j) P := fun s _ ↦ by
    have h1 : ∀ j, AEStronglyMeasurable[ℱ s] (fun ω ↦ G s k j * X s ω j) P := fun j ↦
      (h.aestronglyMeasurable_state s j).const_mul _
    exact aestronglyMeasurable_sum_of_forall h1
  have hpr := integral_mul_eq_of_ae_eq_add_integral_add_sum_itoIntegral h.brownian (T := t)
    (u₁ := errorDrift X Xhat F G K i) (u₂ := fun s ω ↦ ∑ j, G s k j * X s ω j)
    (Y₁ := fun s ω ↦ X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω)
    (Y₂ := fun s ω ↦ Z s ω k) (y₁ := fun ω ↦ X 0 ω i - ∫ ω', X 0 ω' i ∂P) (y₂ := fun _ ↦ 0)
    (φ₁ := errorNoise C D K i) (φ₂ := fun s ↦ Fin.append (fun _ : Fin p ↦ (0 : ℝ)) (D s k))
    (h.measurable_errorDrift hXh hK i) (fun s _ ↦ h.aestronglyMeasurable_errorDrift hXh i s)
    (h.memLp_uncurry_errorDrift hXh hK t i)
    (measurable_uncurry_sum_mul (h.measurable_G k) h.measurable_uncurry_state_coord) hua
    (h.memLp_uncurry_drift_observation t k) (h.aestronglyMeasurable_initial_error i)
    (h.memLp_initial_error i) aestronglyMeasurable_const MemLp.zero' (h.measurable_errorNoise hK i)
    (h.memLp_errorNoise hK t i)
    (measurable_append (a := fun _ _ ↦ 0) (fun _ ↦ measurable_const) (h.measurable_D k))
    (memLp_append (a := fun _ _ ↦ 0) (fun _ ↦ MemLp.zero') fun l ↦
      memLp_two_timeVolume_of_abs_le (h.measurable_D k l) fun s hs ↦ hN s hs k l)
    (fun s _ ↦ h.state_sub_filterProcess_ae_eq hXh hK i s) hobs
  -- the error is orthogonal to the observations
  have e1 : ∀ s, ∫ ω, errorDrift X Xhat F G K i s ω * Z s ω k ∂P = 0 := fun s ↦ by
    simp only [errorDrift]
    rw [integral_sum_mul_mul (Y := fun ω j ↦ X s ω j - Xhat s ω j) fun j ↦
      (h.memLp_error hXh s j).integrable_mul (h.memLp_observation s k)]
    simp only [h.integral_error_mul_observation_eq_zero hXh le_rfl, mul_zero, Finset.sum_const_zero]
  have e2 : ∀ s, ∫ ω, (∑ j, G s k j * X s ω j) *
      (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P =
        ∑ j, G s k j * ∫ ω, X s ω j *
          (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P := fun s ↦
    integral_sum_mul_mul fun j ↦ (h.memLp_state s j).integrable_mul (hYL s)
  -- `K D Dᵀ = S Gᵀ`
  have e3 : ∀ s, ∑ c, errorNoise C D K i s c * Fin.append (fun _ : Fin p ↦ (0 : ℝ)) (D s k) c =
      -∑ j, G s k j * S s i j := fun s ↦ by
    have h1 : ∑ l, (K s * D s) i l * D s k l = ∑ j, G s k j * S s i j := by
      have h2 : ∑ l, (K s * D s) i l * D s k l = (K s * D s * (D s)ᵀ) i k := by
        rw [Matrix.mul_apply]
        rfl
      rw [h2, Matrix.mul_assoc, hKR s, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply, mul_comm]
    simp only [errorNoise]
    rw [sum_append_mul_append]
    simp only [mul_zero, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib, h1]
  simp only [e1, e2, e3, mul_zero, integral_zero, zero_add, integral_neg] at hpr
  -- the integrands are integrable
  have i1 : Integrable (fun s ↦ ∑ j, G s k j *
      ∫ ω, X s ω j * (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P)
        (timeVolume 0 t) := by
    have h1 : ∀ j, Integrable (fun s ↦ G s k j *
        ∫ ω, X s ω j * (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P)
          (timeVolume 0 t) := fun j ↦ by
      refine (h.integrable_integral_state_mul_sub_filterProcess hXh hK i j t).bdd_mul (c := M)
        (h.measurable_G k j).aestronglyMeasurable ?_
      filter_upwards [(ae_restrict_mem measurableSet_Icc :
        ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 t), s ∈ Icc 0 t)] with s hs
      rw [Real.norm_eq_abs]
      exact hM s hs.2 k j
    exact integrable_finsetSum _ fun j _ ↦ h1 j
  have i2 : Integrable (fun s ↦ ∑ j, G s k j * S s i j) (timeVolume 0 t) :=
    integrable_entry (h.isBoundedMeasurableMatrix_G.mul hSb.transpose) k i t
  have e4 : ∀ s, ∑ j, G s k j *
      ∫ ω, X s ω j * (Xhat s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P =
        ∑ j, G s k j * ∫ ω, X s ω j * (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P -
          ∑ j, G s k j * S s i j := fun s ↦ by
    simp only [h.integral_state_mul_sub_filterProcess hXh hS hK]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
  simp only [e4]
  rw [hpr, integral_sub i1 i2, sub_eq_add_neg]

/-- **The filter equation** for a gain `K` with `K D Dᵀ = S Gᵀ`: `X̂_t = W_t` almost surely. -/
private lemma estimate_ae_eq_filterProcess
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P)
    (hS : ∀ t i j, S t i j = ∫ ω, (X t ω i - Xhat t ω i) * (X t ω j - Xhat t ω j) ∂P)
    (hK : IsBoundedMeasurableMatrix K) (hKR : ∀ s, K s * (D s * (D s)ᵀ) = S s * (G s)ᵀ)
    (i : Fin n) (t : ℝ≥0) :
    (fun ω ↦ Xhat t ω i) =ᵐ[P] filterProcess X Xhat V F G D K ℱ P i t := by
  set Δ : ℝ≥0 → Ω → ℝ := fun s ω ↦ Xhat s ω i - filterProcess X Xhat V F G D K ℱ P i s ω with hΔ
  have hΔL : ∀ s, MemLp (Δ s) 2 P := fun s ↦
    (hXh.memLp s i).sub (h.memLp_filterProcess hXh hK i s)
  have hYL : ∀ s, MemLp (fun ω ↦ X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) 2 P :=
    fun s ↦ (h.memLp_state s i).sub (h.memLp_filterProcess hXh hK i s)
  have hrep := fun s (_ : s ≤ t) ↦ h.state_sub_filterProcess_ae_eq hXh hK i s
  obtain ⟨R₁, hR₁⟩ := exists_integral_sq_le_of_ae_eq_add_integral_add_sum_itoIntegral h.brownian
    (T := t) (Y := fun s ω ↦ X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω)
    (h.measurable_errorDrift hXh hK i) (fun s _ ↦ h.aestronglyMeasurable_errorDrift hXh i s)
    (h.memLp_uncurry_errorDrift hXh hK t i) (h.aestronglyMeasurable_initial_error i)
    (h.memLp_initial_error i) (h.measurable_errorNoise hK i) (h.memLp_errorNoise hK t i) hrep
  obtain ⟨R₂, hR₂⟩ := h.exists_integral_sq_state_le t
  have key := h.ae_eq_zero_of_integral_mul_observation_eq (T := t) (Δ := Δ) (fun s _ ↦ hΔL s)
    (fun s _ ↦ ?_) (fun s _ ↦ ?_) (R := 2 * R₁ + 2 * R₂) (fun s hs ↦ ?_) (fun j ↦ ?_)
    (fun s hs q hq k ↦ ?_) t le_rfl
  · filter_upwards [key] with ω hω
    exact sub_eq_zero.1 hω
  · -- `Δ_s ∈ L(Z, s)`
    have h1 := Submodule.sub_mem _ (hXh.toLp_mem s i) (h.toLp_filterProcess_mem hXh hK i s)
    rwa [← MemLp.toLp_sub] at h1
  · -- `E[Δ_s] = 0`
    have h1 := integral_mul_eq_add_integral_add_of_ae_eq (b := s) (ζ := fun _ ↦ 1)
      (h.memLp_uncurry_errorDrift hXh hK s i) (h.memLp_initial_error i)
      (memLp_sum_itoIntegral (noisePair U V) ℱ P s (errorNoise C D K i))
      (h.state_sub_filterProcess_ae_eq hXh hK i s) (memLp_const 1)
    have h2 : ∀ q, ∫ ω, 1 * errorDrift X Xhat F G K i q ω ∂P = 0 := fun q ↦
      h.integral_mul_errorDrift_eq_zero hXh i (memLp_const 1) fun j ↦ by
        simpa only [one_mul] using hXh.integral_error_eq_zero j (h.memLp_state q j)
    have h3 := integral_mul_sum_itoIntegral_eq_zero h.brownian (h.measurable_errorNoise hK i)
      (h.memLp_errorNoise hK s i) (Y := fun _ ↦ 1) aestronglyMeasurable_const (memLp_const 1)
    have h4 : ∫ ω, 1 * (X 0 ω i - ∫ ω', X 0 ω' i ∂P) ∂P = 0 := by
      simp only [one_mul]
      rw [integral_sub ((h.memLp_state 0 i).integrable one_le_two) (integrable_const _)]
      simp
    rw [h4, h3] at h1
    simp only [h2] at h1
    simp only [integral_zero, add_zero, one_mul] at h1
    have h5 := hXh.integral_error_eq_zero i (h.memLp_state s i)
    calc ∫ ω, Δ s ω ∂P = ∫ ω, (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P -
          ∫ ω, (X s ω i - Xhat s ω i) ∂P := by
          rw [← integral_sub ((hYL s).integrable one_le_two)
            ((h.memLp_error hXh s i).integrable one_le_two)]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp only [hΔ]
          ring
      _ = 0 := by rw [h1, h5, sub_zero]
  · -- `E[Δ_s²]` is bounded on `[0, t]`
    have i1 : Integrable (fun ω ↦
        2 * (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ^ 2) P :=
      (hYL s).integrable_sq.const_mul 2
    have i2 : Integrable (fun ω ↦ 2 * (X s ω i - Xhat s ω i) ^ 2) P :=
      (h.memLp_error hXh s i).integrable_sq.const_mul 2
    calc ∫ ω, Δ s ω ^ 2 ∂P
        ≤ ∫ ω, (2 * (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ^ 2 +
            2 * (X s ω i - Xhat s ω i) ^ 2) ∂P := by
          refine integral_mono (hΔL s).integrable_sq (i1.add i2) fun ω ↦ ?_
          simp only [hΔ]
          nlinarith [sq_nonneg (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω +
            (X s ω i - Xhat s ω i))]
      _ = 2 * ∫ ω, (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ^ 2 ∂P +
            2 * ∫ ω, (X s ω i - Xhat s ω i) ^ 2 ∂P := by
          rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
      _ ≤ 2 * R₁ + 2 * R₂ := by
          have h1 := (hXh.integral_sq_le h.memLp_state s i).1.trans (hR₂ s hs i)
          have h2 := hR₁ s hs
          linarith
  · -- `q ↦ E[X_q^j Δ_q]` is measurable
    have h1 := (h.integrable_integral_state_mul_sub_filterProcess hXh hK i j
      t).aestronglyMeasurable.sub
        ((h.isBoundedMeasurableMatrix_errorCovariance hXh hS).measurable i j).aestronglyMeasurable
    exact h1.congr (ae_of_all _ fun q ↦
      (h.integral_state_mul_sub_filterProcess hXh hS hK i j q).symm)
  · -- `E[Δ_s Z_q^k] = E[(X_s - W_s) Z_q^k] = E[(X_q - W_q) Z_q^k]`
    have i1 : Integrable (fun ω ↦
        Z q ω k * (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω)) P :=
      (h.memLp_observation q k).integrable_mul (hYL s)
    have i2 : Integrable (fun ω ↦ (X s ω i - Xhat s ω i) * Z q ω k) P :=
      (h.memLp_error hXh s i).integrable_mul (h.memLp_observation q k)
    have e1 : ∫ ω, Δ s ω * Z q ω k ∂P =
        ∫ ω, Z q ω k * (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P := by
      rw [← sub_zero (∫ ω, Z q ω k * (X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω) ∂P),
        ← h.integral_error_mul_observation_eq_zero hXh hq i k, ← integral_sub i1 i2]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [hΔ]
      ring
    have e2 := integral_mul_eq_integral_mul_of_orthogonal h.brownian (T := t)
      (Y := fun s ω ↦ X s ω i - filterProcess X Xhat V F G D K ℱ P i s ω)
      (h.memLp_uncurry_errorDrift hXh hK t i) (h.memLp_initial_error i)
      (h.measurable_errorNoise hK i) (h.memLp_errorNoise hK t i) hrep hq hs
      (h.aestronglyMeasurable_observation q k) (h.memLp_observation q k) fun u hqu _ ↦
        h.integral_mul_errorDrift_eq_zero hXh i (h.memLp_observation q k) fun j ↦ by
          rw [← h.integral_error_mul_observation_eq_zero hXh hqu j k]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)
    rw [e1, e2, ← h.integral_sub_filterProcess_mul_observation hXh hS hK hKR i k q]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)

/-- The gain `K = S Gᵀ (D Dᵀ)⁻¹` is measurable, and bounded on bounded intervals. -/
theorem isBoundedMeasurableMatrix_gain
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P)
    (hS : ∀ t i j, S t i j = ∫ ω, (X t ω i - Xhat t ω i) * (X t ω j - Xhat t ω j) ∂P) :
    IsBoundedMeasurableMatrix fun s ↦ S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ :=
  ((h.isBoundedMeasurableMatrix_errorCovariance hXh hS).mul
    h.isBoundedMeasurableMatrix_G.transpose).mul h.isBoundedMeasurableMatrix_inv

/-- **The filter equation** (Øksendal, Theorem 6.3.1, (6.3.3)): in the multidimensional linear
filtering problem, let `X̂` be a jointly measurable version of the projections of the `X_t^i` onto
`L(Z, t)`, `S(t) = E[(X_t - X̂_t) (X_t - X̂_t)ᵀ]` and `K = S Gᵀ (D Dᵀ)⁻¹`. Then, for each `t` and
each coordinate, almost surely `X̂_t = E[X_0] + ∫_0^t (F - K G) X̂ ds + ∫_0^t K dZ`, where
`∫_0^t K dZ = ∫_0^t K G X ds + ∫_0^t K D dV`. -/
theorem estimate_ae_eq_of_isFilteringEstimateMultidim
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P)
    (hS : ∀ t i j, S t i j = ∫ ω, (X t ω i - Xhat t ω i) * (X t ω j - Xhat t ω j) ∂P) (t : ℝ≥0)
    (i : Fin n) :
    (fun ω ↦ Xhat t ω i) =ᵐ[P] fun ω ↦ ∫ ω', X 0 ω' i ∂P +
      ∫ s, ∑ j, (F s - S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ * G s) i j * Xhat s ω j ∂(timeVolume 0 t) +
        (∫ s, ∑ j, (S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ * G s) i j * X s ω j ∂(timeVolume 0 t) +
          ∑ l, itoIntegral (fun s ω ↦ V s ω l) ℱ P 0 t
            (fun s _ ↦ (S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ * D s) i l) ω) :=
  h.estimate_ae_eq_filterProcess hXh hS (h.isBoundedMeasurableMatrix_gain hXh hS)
    (fun s ↦ gain_mul_eq (S s) (G s) (D s) (h.isUnit_mul_transpose s)) i t

/-! ### The Riccati equation -/

/-- **The Riccati equation in integral form** (Øksendal, Theorem 6.3.1, (6.3.4)): in the
multidimensional linear filtering problem, let `X̂` be a jointly measurable version of the
projections of the `X_t^i` onto `L(Z, t)`. Then `S(t) = E[(X_t - X̂_t) (X_t - X̂_t)ᵀ]` satisfies,
entry by entry, `S(t) = S₀ + ∫_0^t (F S + S Fᵀ - S Gᵀ (D Dᵀ)⁻¹ G S + C Cᵀ) ds`, with
`S₀ = E[(X_0 - E[X_0]) (X_0 - E[X_0])ᵀ]`. -/
theorem errorCovariance_eq_of_isFilteringEstimateMultidim
    (h : IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P)
    (hXh : IsFilteringEstimateMultidim X Z Xhat P)
    (hS : ∀ t i j, S t i j = ∫ ω, (X t ω i - Xhat t ω i) * (X t ω j - Xhat t ω j) ∂P) (t : ℝ≥0)
    (i j : Fin n) :
    S t i j =
      ∫ ω, (X 0 ω i - ∫ ω', X 0 ω' i ∂P) * (X 0 ω j - ∫ ω', X 0 ω' j ∂P) ∂P +
        ∫ s, (F s * S s + S s * (F s)ᵀ - S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ * G s * S s +
          C s * (C s)ᵀ) i j ∂(timeVolume 0 t) := by
  set K : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ := fun s ↦ S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ with hKdef
  have hK : IsBoundedMeasurableMatrix K := h.isBoundedMeasurableMatrix_gain hXh hS
  have hKR : ∀ s, K s * (D s * (D s)ᵀ) = S s * (G s)ᵀ := fun s ↦
    gain_mul_eq (S s) (G s) (D s) (h.isUnit_mul_transpose s)
  have hSb := h.isBoundedMeasurableMatrix_errorCovariance hXh hS
  have hA := h.isBoundedMeasurableMatrix_F.sub (hK.mul h.isBoundedMeasurableMatrix_G)
  have hKD := hK.mul h.isBoundedMeasurableMatrix_D
  have hSsymm : ∀ s, (S s)ᵀ = S s := fun s ↦ by
    ext a b
    rw [Matrix.transpose_apply, hS, hS]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)
  -- the equation of the error `X - X̂ = X - W`
  have hrep : ∀ a, ∀ s ≤ t, (fun ω ↦ X s ω a - Xhat s ω a) =ᵐ[P] fun ω ↦
      X 0 ω a - ∫ ω', X 0 ω' a ∂P + ∫ q, errorDrift X Xhat F G K a q ω ∂(timeVolume 0 s) +
        ∑ c, itoIntegral (fun s ω ↦ noisePair U V s ω c) ℱ P 0 s
          (fun s _ ↦ errorNoise C D K a s c) ω := fun a s _ ↦ by
    filter_upwards [h.estimate_ae_eq_filterProcess hXh hS hK hKR a s,
      h.state_sub_filterProcess_ae_eq hXh hK a s] with ω h1 h2
    rw [h1, h2]
  have hpr := integral_mul_eq_of_ae_eq_add_integral_add_sum_itoIntegral h.brownian (T := t)
    (u₁ := errorDrift X Xhat F G K i) (u₂ := errorDrift X Xhat F G K j)
    (Y₁ := fun s ω ↦ X s ω i - Xhat s ω i) (Y₂ := fun s ω ↦ X s ω j - Xhat s ω j)
    (φ₁ := errorNoise C D K i) (φ₂ := errorNoise C D K j)
    (h.measurable_errorDrift hXh hK i) (fun s _ ↦ h.aestronglyMeasurable_errorDrift hXh i s)
    (h.memLp_uncurry_errorDrift hXh hK t i)
    (h.measurable_errorDrift hXh hK j) (fun s _ ↦ h.aestronglyMeasurable_errorDrift hXh j s)
    (h.memLp_uncurry_errorDrift hXh hK t j) (h.aestronglyMeasurable_initial_error i)
    (h.memLp_initial_error i) (h.aestronglyMeasurable_initial_error j) (h.memLp_initial_error j)
    (h.measurable_errorNoise hK i) (h.memLp_errorNoise hK t i) (h.measurable_errorNoise hK j)
    (h.memLp_errorNoise hK t j) (hrep i) (hrep j)
  have hd : ∀ a b s, ∫ ω, errorDrift X Xhat F G K a s ω * (X s ω b - Xhat s ω b) ∂P =
      ((F s - K s * G s) * S s) a b := fun a b s ↦ by
    simp only [errorDrift]
    rw [integral_sum_mul_mul (Y := fun ω j ↦ X s ω j - Xhat s ω j) fun j ↦
      (h.memLp_error hXh s j).integrable_mul (h.memLp_error hXh s b), Matrix.mul_apply]
    simp only [hS]
  have hn : ∀ s, ∑ c, errorNoise C D K i s c * errorNoise C D K j s c =
      (C s * (C s)ᵀ) i j + (K s * D s * (K s * D s)ᵀ) i j := fun s ↦ by
    simp only [errorNoise]
    rw [sum_append_mul_append, Matrix.mul_apply, Matrix.mul_apply]
    simp only [neg_mul_neg, Matrix.transpose_apply]
  simp only [hd, hn] at hpr
  have i1 : Integrable (fun s ↦ ((F s - K s * G s) * S s) i j) (timeVolume 0 t) :=
    integrable_entry (hA.mul hSb) i j t
  have i2 : Integrable (fun s ↦ ((F s - K s * G s) * S s) j i) (timeVolume 0 t) :=
    integrable_entry (hA.mul hSb) j i t
  have i3 : Integrable (fun s ↦ (C s * (C s)ᵀ) i j + (K s * D s * (K s * D s)ᵀ) i j)
      (timeVolume 0 t) :=
    (integrable_entry (h.isBoundedMeasurableMatrix_C.mul h.isBoundedMeasurableMatrix_C.transpose)
      i j t).add (integrable_entry (hKD.mul hKD.transpose) i j t)
  have i12 : Integrable (fun s ↦ ((F s - K s * G s) * S s) i j + ((F s - K s * G s) * S s) j i)
      (timeVolume 0 t) := i1.add i2
  have e1 : ∀ s, (F s * S s + S s * (F s)ᵀ - S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ * G s * S s +
      C s * (C s)ᵀ) i j = ((F s - K s * G s) * S s) i j + ((F s - K s * G s) * S s) j i +
        ((C s * (C s)ᵀ) i j + (K s * D s * (K s * D s)ᵀ) i j) := fun s ↦ by
    have h1 : S s * (F s - K s * G s)ᵀ = ((F s - K s * G s) * S s)ᵀ := by
      rw [Matrix.transpose_mul, hSsymm s]
    rw [← riccati_matrix_identity (F s) (S s) (C s) (G s) (D s) (hSsymm s)
      (h.isUnit_mul_transpose s)]
    change ((F s - K s * G s) * S s + S s * (F s - K s * G s)ᵀ + C s * (C s)ᵀ +
      K s * D s * (K s * D s)ᵀ) i j = _
    rw [h1]
    simp only [Matrix.add_apply, Matrix.transpose_apply]
    ring
  simp only [e1]
  rw [hS t i j, hpr, integral_add i12 i3, integral_add i1 i2]
  ring

end IsLinearFilteringProblemMultidim

end AnalysisBase.Stochastic
