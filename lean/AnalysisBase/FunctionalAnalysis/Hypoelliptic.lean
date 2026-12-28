/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.HypoellipticWeightedC

/-!
# Hypoelliptic constant-coefficient differential operators via the closed graph theorem

This file defines constant-coefficient partial differential operators `P(i D)` on `ℝⁿ`,
hypoelliptic polynomials, and proves Friedman's necessary condition for hypoellipticity via the
closed graph theorem, following A. Friedman, *Foundations of Modern Analysis* (Dover, 1982), §4.7,
Definition and Theorems 4.7.3–4.7.4 (printed pp. 146–148).

## Main declarations

* `AnalysisBase.FunctionalAnalysis.multiPartialDeriv`: iterated partial derivative `D^α u` defined
  from `iteratedFDeriv`.
* `AnalysisBase.FunctionalAnalysis.constCoeffOpI`: the constant-coefficient operator `P(i D)`.
* `AnalysisBase.FunctionalAnalysis.IsHypoellipticOn`: hypoellipticity of `P` on `Ω ⊆ ℝⁿ`
  (Friedman §4.7, Definition, p. 147).
* `AnalysisBase.FunctionalAnalysis.ComplexZeroTendstoIm`: condition (ii) of Theorem 4.7.3
  (`|τ| → ∞` as `|σ| → ∞` along complex zeros `σ + i τ` of `P`, p. 147).
* `AnalysisBase.FunctionalAnalysis.hypoelliptic_necessary_of_regularity`: Friedman §4.7,
  Theorem 4.7.4, pp. 147–148 (`Hypoelliptic-Necessary-Condition-Of-Regularity`).
* `AnalysisBase.FunctionalAnalysis.hypoelliptic_implies_complexZeroTendstoIm`: Friedman §4.7,
  Theorem 4.7.3 (necessary direction (ii)), p. 147 (`Hypoelliptic-Necessary-Condition`).
-/

open Set Filter Topology
open scoped BigOperators RealInnerProductSpace ContDiff
open AnalysisBase.FunctionalAnalysis.Hypoelliptic

namespace AnalysisBase.FunctionalAnalysis

noncomputable section

/-! ### Constant-coefficient differential operators `P(i D)` and hypoellipticity -/

/-- Canonical list of standard basis vectors containing `α j` copies of
`EuclideanSpace.single j 1` for each `j : Fin n`. -/
private def multiIndexBasisList {n : ℕ} (α : Fin n →₀ ℕ) :
    List (EuclideanSpace ℝ (Fin n)) :=
  (List.finRange n).flatMap fun j => List.replicate (α j) (EuclideanSpace.single j (1 : ℝ))

private lemma length_multiIndexBasisList {n : ℕ} (α : Fin n →₀ ℕ) :
    (multiIndexBasisList α).length = α.sum (fun _ k => k) := by
  have hmap : ((List.finRange n).map fun j => α j).sum = ∑ j : Fin n, α j := by
    rw [Fin.sum_univ_def]
  rw [multiIndexBasisList, List.length_flatMap]
  simp only [List.length_replicate, hmap]
  exact (Finsupp.sum_fintype α (fun _ k => k) (fun _ => rfl)).symm

/-- Canonical tuple of standard basis vectors indexed by `Fin (α.sum fun _ k => k)`. -/
private def multiIndexBasisTuple {n : ℕ} (α : Fin n →₀ ℕ) :
    Fin (α.sum fun _ k => k) → EuclideanSpace ℝ (Fin n) :=
  fun i => (multiIndexBasisList α).get (i.cast (length_multiIndexBasisList α).symm)

/-- **Iterated partial derivative `D^α u`** (`Constant-Coefficient-Differential-Operator`,
A. Friedman, *Foundations of Modern Analysis*, §4.7, printed p. 146). Evaluates the `|α|`-th
Fréchet derivative `iteratedFDeriv ℝ |α| u x` on the canonical tuple with `α j` copies of the
`j`-th standard basis vector. -/
def multiPartialDeriv {n : ℕ} (α : Fin n →₀ ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  iteratedFDeriv ℝ (α.sum fun _ k => k) u x (multiIndexBasisTuple α)

/-- **Constant-coefficient differential operator `P(i D)`**
(`Constant-Coefficient-Differential-Operator`, A. Friedman, *Foundations of Modern Analysis*,
§4.7, printed pp. 146–147). For a complex polynomial `P(z) = ∑_α a_α z^α`, applies
`∑_α a_α i^{|α|} D^α u(x)`. -/
def constCoeffOpI {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ α ∈ P.support, P.coeff α * Complex.I ^ (α.sum fun _ k => k) * multiPartialDeriv α u x

/-- **Hypoelliptic polynomial** (`Hypoelliptic-Polynomial`, A. Friedman, *Foundations of Modern
Analysis*, §4.7, Definition, printed p. 147). A polynomial `P ∈ ℂ[z₁, …, zₙ]` of total degree `m`
is hypoelliptic on `Ω ⊆ ℝⁿ` if every `u ∈ C^m(Ω; ℂ)` satisfying `P(i D) u = 0` on `Ω` belongs
to `C^∞(Ω; ℂ)`. -/
def IsHypoellipticOn {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin n) → ℂ,
    ContDiffOn ℝ P.totalDegree u Ω →
    (∀ x ∈ Ω, constCoeffOpI P u x = 0) →
    ContDiffOn ℝ ∞ u Ω

/-- **Condition (ii) of Theorem 4.7.3** (A. Friedman, *Foundations of Modern Analysis*, §4.7,
printed p. 147). Along complex zeros `s = σ + i τ` of `P` (`σ, τ ∈ ℝⁿ`), `‖τ‖ → ∞` whenever
`‖σ‖ → ∞`. -/
def ComplexZeroTendstoIm {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ σ τ : EuclideanSpace ℝ (Fin n),
    MvPolynomial.eval (fun j => (σ j : ℂ) + Complex.I * (τ j : ℂ)) P = 0 →
    R ≤ ‖σ‖ → M ≤ ‖τ‖

/-! ### Plane-wave solutions `x ↦ exp (-i (x - x₀) · s)` -/

/-- The `ℝ`-linear phase functional `v ↦ -i ∑_j v_j s_j`. -/
private def phaseMap {n : ℕ} (s : Fin n → ℂ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => -Complex.I * ∑ j : Fin n, (v j : ℂ) * s j
      map_add' := fun v w => by
        simp [Finset.sum_add_distrib, add_mul, mul_add]
      map_smul' := fun c v => by
        simp [Finset.mul_sum, mul_assoc, mul_left_comm] }

private lemma phaseMap_apply {n : ℕ} (s : Fin n → ℂ) (v : EuclideanSpace ℝ (Fin n)) :
    phaseMap s v = -Complex.I * ∑ j : Fin n, (v j : ℂ) * s j :=
  rfl

private lemma phaseMap_single {n : ℕ} (s : Fin n → ℂ) (j : Fin n) :
    phaseMap s (EuclideanSpace.single j (1 : ℝ)) = -Complex.I * s j := by
  rw [phaseMap_apply]
  have hsum : ∑ k : Fin n, ((EuclideanSpace.single j (1 : ℝ) k : ℝ) : ℂ) * s k = s j := by
    rw [Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro k _ hkj
      simp [EuclideanSpace.single, hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum]

/-- Exponential plane wave `x ↦ exp (-i (x - x₀) · s)`. -/
private def planeWave {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (s : Fin n → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (phaseMap s (x - x₀))

private lemma contDiff_planeWave {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (s : Fin n → ℂ) :
    ContDiff ℝ ∞ (planeWave x₀ s) :=
  Complex.contDiff_exp.comp ((phaseMap s).contDiff.comp (contDiff_id.sub contDiff_const))

private lemma hasFDerivAt_planeWave {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (s : Fin n → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (planeWave x₀ s) (planeWave x₀ s x • phaseMap s) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => phaseMap s (y - x₀))
      (phaseMap s) x := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y - x₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      (hasFDerivAt_id x).sub_const x₀
    have hc := (phaseMap s).hasFDerivAt.comp x hsub
    simpa [Function.comp_def] using hc
  have hexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Complex.exp (phaseMap s (x - x₀)))).restrictScalars ℝ)
      (phaseMap s (x - x₀)) :=
    (Complex.hasDerivAt_exp (phaseMap s (x - x₀))).hasFDerivAt.restrictScalars ℝ
  have hcomp := hexp.comp x h1
  have hderiv_eq : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (Complex.exp (phaseMap s (x - x₀)))).restrictScalars ℝ).comp (phaseMap s) =
      planeWave x₀ s x • phaseMap s := by
    ext v
    simp [planeWave, mul_comm]
  rw [hderiv_eq] at hcomp
  exact hcomp

private lemma iteratedFDeriv_planeWave {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (s : Fin n → ℂ) :
    ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (v : Fin k → EuclideanSpace ℝ (Fin n)),
      iteratedFDeriv ℝ k (planeWave x₀ s) x v =
        planeWave x₀ s x * ∏ i : Fin k, phaseMap s (v i) := by
  intro k
  induction k with
  | zero =>
    intro x v
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro x v
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (planeWave x₀ s)) x := by
      have hcd : ContDiff ℝ ∞ (iteratedFDeriv ℝ k (planeWave x₀ s)) :=
        (contDiff_planeWave x₀ s).iteratedFDeriv_right (by simp)
      exact hcd.differentiable (by simp) x
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have hfun : (fun y => iteratedFDeriv ℝ k (planeWave x₀ s) y (Fin.tail v)) =
        (fun y => planeWave x₀ s y * ∏ i : Fin k, phaseMap s (v i.succ)) := by
      ext y
      exact ih y (Fin.tail v)
    rw [hfun]
    have hfd : HasFDerivAt (fun y => planeWave x₀ s y * ∏ i : Fin k, phaseMap s (v i.succ))
        ((∏ i : Fin k, phaseMap s (v i.succ)) • (planeWave x₀ s x • phaseMap s)) x := by
      have hmul := (hasFDerivAt_planeWave x₀ s x).mul_const (∏ i : Fin k, phaseMap s (v i.succ))
      convert hmul using 1
    rw [hfd.fderiv]
    simp only [smul_apply, smul_eq_mul, Fin.prod_univ_succ]
    ring

private lemma norm_planeWave {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (σ τ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖planeWave x₀ (fun j => (σ j : ℂ) + Complex.I * (τ j : ℂ)) x‖ =
      Real.exp ⟪x - x₀, τ⟫ := by
  rw [planeWave, Complex.norm_exp, phaseMap_apply]
  congr 1
  simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    add_zero, zero_add]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma norm_iteratedFDeriv_planeWave_le {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s : Fin n → ℂ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (planeWave x₀ s) x‖ ≤ ‖phaseMap s‖ ^ k * ‖planeWave x₀ s x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [iteratedFDeriv_planeWave, norm_mul, norm_prod]
  have hprod : ∏ i : Fin k, ‖phaseMap s (v i)‖ ≤ ∏ i : Fin k, (‖phaseMap s‖ * ‖v i‖) := by
    gcongr with i _
    exact (phaseMap s).le_opNorm (v i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  calc ‖planeWave x₀ s x‖ * ∏ i : Fin k, ‖phaseMap s (v i)‖
      ≤ ‖planeWave x₀ s x‖ * (‖phaseMap s‖ ^ k * ∏ i : Fin k, ‖v i‖) := by gcongr
    _ = ‖phaseMap s‖ ^ k * ‖planeWave x₀ s x‖ * ∏ i : Fin k, ‖v i‖ := by ring

private lemma norm_iteratedFDeriv_planeWave_ge {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s : Fin n → ℂ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖phaseMap s‖ ^ k * ‖planeWave x₀ s x‖ ≤ ‖iteratedFDeriv ℝ k (planeWave x₀ s) x‖ := by
  by_cases h0 : ‖phaseMap s‖ = 0
  · cases k with
    | zero =>
      simp [iteratedFDeriv_zero_eq_comp]
    | succ k =>
      simp [h0]
  · have hpos : 0 < ‖phaseMap s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hcont : ContinuousAt (fun t : ℝ => t ^ k * ‖planeWave x₀ s x‖) ‖phaseMap s‖ :=
      (continuous_pow k).continuousAt.mul continuousAt_const
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδ_lt⟩ := hcont ε hε
    set c : ℝ := max 0 (‖phaseMap s‖ - δ / 2)
    have hc_lt : c < ‖phaseMap s‖ := by
      simp only [c, max_lt_iff]
      exact ⟨hpos, by linarith⟩
    have hc_nn : 0 ≤ c := le_max_left _ _
    have hex : ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ c < ‖phaseMap s v‖ := by
      by_contra hno
      push Not at hno
      have hle : ‖phaseMap s‖ ≤ c := by
        refine ContinuousLinearMap.opNorm_le_bound _ hc_nn fun v => ?_
        by_cases hv : v = 0
        · simp [hv]
        · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos),
              inv_mul_cancel₀ hvpos.ne']
          have h1 := hno (‖v‖⁻¹ • v) hunit
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)] at h1
          rwa [inv_mul_le_iff₀ hvpos, mul_comm] at h1
      linarith
    obtain ⟨v, hv1, hcv⟩ := hex
    have hle_eval : ‖phaseMap s v‖ ^ k * ‖planeWave x₀ s x‖ ≤
        ‖iteratedFDeriv ℝ k (planeWave x₀ s) x‖ := by
      have h := (iteratedFDeriv ℝ k (planeWave x₀ s) x).le_opNorm (fun _ : Fin k => v)
      rw [iteratedFDeriv_planeWave, norm_mul, norm_prod, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hv1, one_pow,
        mul_one, mul_comm] at h
      exact h
    have hck : c ^ k * ‖planeWave x₀ s x‖ ≤ ‖phaseMap s v‖ ^ k * ‖planeWave x₀ s x‖ := by
      gcongr
    have hdist : dist c ‖phaseMap s‖ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      have : ‖phaseMap s‖ - δ / 2 ≤ c := le_max_right _ _
      linarith
    have hdiff := hδ_lt hdist
    rw [Real.dist_eq] at hdiff
    have h1 := (abs_lt.mp hdiff).1
    linarith

private lemma list_prod_flatMap {α : Type*} (l : List α) (f : α → List ℂ) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma list_prod_eq_finset_prod (l : List ℂ) :
    l.prod = ∏ i : Fin l.length, l.get i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, ih]
    symm
    exact Fin.prod_univ_succ (f := fun i : Fin (a :: l).length => (a :: l).get i)

private lemma prod_multiIndexBasisTuple {n : ℕ} (α : Fin n →₀ ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    ∏ i : Fin (α.sum fun _ k => k), g (multiIndexBasisTuple α i) =
      ∏ j : Fin n, g (EuclideanSpace.single j (1 : ℝ)) ^ (α j) := by
  have h1 : ∏ i : Fin (α.sum fun _ k => k), g (multiIndexBasisTuple α i) =
      ((multiIndexBasisList α).map g).prod := by
    rw [list_prod_eq_finset_prod]
    refine Finset.prod_equiv (finCongr (by rw [List.length_map, length_multiIndexBasisList]))
      (fun _ => by simp) fun i _ => ?_
    simp [multiIndexBasisTuple]
  rw [h1, multiIndexBasisList, List.map_flatMap, list_prod_flatMap]
  have h2 : (List.finRange n).map
      (fun j => ((List.replicate (α j) (EuclideanSpace.single j (1 : ℝ))).map g).prod) =
      (List.finRange n).map (fun j => g (EuclideanSpace.single j (1 : ℝ)) ^ (α j)) := by
    congr 1
    ext j
    simp [List.map_replicate, List.prod_replicate]
  rw [h2, Fin.prod_univ_def]

private lemma constCoeffOpI_planeWave {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s : Fin n → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    constCoeffOpI P (planeWave x₀ s) x = MvPolynomial.eval s P * planeWave x₀ s x := by
  unfold constCoeffOpI multiPartialDeriv
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [iteratedFDeriv_planeWave, prod_multiIndexBasisTuple]
  have hprod : ∏ j : Fin n, phaseMap s (EuclideanSpace.single j (1 : ℝ)) ^ (α j) =
      (-Complex.I) ^ (α.sum fun _ k => k) * ∏ j : Fin n, s j ^ (α j) := by
    simp_rw [phaseMap_single, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finsupp.sum_fintype (h := fun _ => rfl)]
  rw [hprod]
  have hI : Complex.I ^ (α.sum fun _ k => k) * (-Complex.I) ^ (α.sum fun _ k => k) = 1 := by
    rw [← mul_pow]
    simp
  calc P.coeff α * Complex.I ^ (α.sum fun _ k => k) *
        (planeWave x₀ s x * ((-Complex.I) ^ (α.sum fun _ k => k) * ∏ j : Fin n, s j ^ (α j)))
      = P.coeff α * (Complex.I ^ (α.sum fun _ k => k) * (-Complex.I) ^ (α.sum fun _ k => k)) *
          (∏ j : Fin n, s j ^ (α j)) * planeWave x₀ s x := by ring
    _ = P.coeff α * (∏ j : Fin n, s j ^ (α j)) * planeWave x₀ s x := by rw [hI, mul_one]


/-! ### Theorems 4.7.4 and 4.7.3 (necessary condition) -/

/-- **Necessary condition for hypoellipticity via the closed graph theorem**
(`Hypoelliptic-Necessary-Condition-Of-Regularity`, A. Friedman, *Foundations of Modern Analysis*,
§4.7, Theorem 4.7.4, printed pp. 147–148).
Let `P ∈ ℂ[z₁, …, zₙ]` have total degree at most `h : ℕ`, and let `Ω ⊆ ℝⁿ` be a nonempty open set.
If every `u ∈ C^h(Ω; ℂ)` satisfying `P(i D) u = 0` on `Ω` also belongs to `C^{h+1}(Ω; ℂ)`, then
along complex zeros `s = σ + i τ` of `P`, `‖τ‖ → ∞` whenever `‖σ‖ → ∞`.

Comparison with the source's wording:
* Friedman assumes `Ω ⊆ ℝⁿ` is a domain and shifts coordinates so `0 ∈ Ω`. Connectedness of `Ω`
  is not used in the proof, so we assume only `IsOpen Ω` and `Ω.Nonempty`, centering the Gaussian
  weight `exp (-‖x - x₀‖²)` and the compactly contained ball `ball x₀ r ⊆ Ω` at an arbitrary
  point `x₀ ∈ Ω`. -/
theorem hypoelliptic_necessary_of_regularity {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty)
    {h : ℕ} (hh : P.totalDegree ≤ h)
    (hreg : ∀ u : EuclideanSpace ℝ (Fin n) → ℂ,
      ContDiffOn ℝ h u Ω → (∀ x ∈ Ω, constCoeffOpI P u x = 0) →
      ContDiffOn ℝ (h + 1 : ℕ) u Ω) :
    ComplexZeroTendstoIm P := by
  classical
  obtain ⟨x₀, hx₀⟩ := hΩne
  -- Choose `r > 0` with `closedBall x₀ r ⊆ Ω`
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  set r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcl_sub : Metric.closedBall x₀ r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  have hball_sub : Metric.ball x₀ r ⊆ Ω := Metric.ball_subset_closedBall.trans hcl_sub
  -- Weight data for `X` (`Ω`, weight `exp (-‖x - x₀‖²)`) and `Y` (`ball x₀ r`, weight `1`)
  let DX : WeightData n :=
    { U := Ω
      isOpen := hΩ
      w := fun x => Real.exp (-‖x - x₀‖ ^ 2)
      w_cont := Real.continuous_exp.comp (((continuous_id.sub continuous_const).norm.pow 2).neg)
      w_pos := fun x => Real.exp_pos _ }
  let DY : WeightData n :=
    { U := Metric.ball x₀ r
      isOpen := Metric.isOpen_ball
      w := fun _ => 1
      w_cont := continuous_const
      w_pos := fun _ => one_pos }
  -- Closed solution subspace `X ⊆ WeightedC DX h`
  let Xsub : Submodule ℝ (WeightedC DX h) :=
    { carrier := {u | ∀ x ∈ Ω, constCoeffOpI P u.toFun x = 0}
      zero_mem' := fun x _ => by
        unfold constCoeffOpI multiPartialDeriv
        change ∑ α ∈ P.support, P.coeff α * Complex.I ^ (α.sum fun _ k => k) *
          iteratedFDeriv ℝ (α.sum fun _ k => k) (0 : EuclideanSpace ℝ (Fin n) → ℂ) x
            (multiIndexBasisTuple α) = 0
        simp
      add_mem' := by
        intro u v hu hv x hx
        have hadd : constCoeffOpI P (u + v).toFun x =
            constCoeffOpI P u.toFun x + constCoeffOpI P v.toFun x := by
          unfold constCoeffOpI multiPartialDeriv
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α hα => ?_
          have hdeg : (α.sum fun _ k => k) ≤ h :=
            (MvPolynomial.le_totalDegree hα).trans hh
          change P.coeff α * Complex.I ^ (α.sum fun _ k => k) *
              iteratedFDeriv ℝ (α.sum fun _ k => k) (u.toFun + v.toFun) x
                (multiIndexBasisTuple α) = _
          rw [WeightedC.iteratedFDeriv_add_on hdeg hx, add_apply, mul_add]
        rw [hadd, hu x hx, hv x hx, add_zero]
      smul_mem' := by
        intro c u hu x hx
        have hsmul : constCoeffOpI P (c • u).toFun x = c • constCoeffOpI P u.toFun x := by
          unfold constCoeffOpI multiPartialDeriv
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun α hα => ?_
          have hdeg : (α.sum fun _ k => k) ≤ h :=
            (MvPolynomial.le_totalDegree hα).trans hh
          have hcd : ContDiffAt ℝ ((α.sum fun _ k => k) : ℕ) u.toFun x :=
            (u.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast hdeg)
          change P.coeff α * Complex.I ^ (α.sum fun _ k => k) *
              iteratedFDeriv ℝ (α.sum fun _ k => k) (c • u.toFun) x
                (multiIndexBasisTuple α) = _
          rw [iteratedFDeriv_const_smul_apply hcd, smul_apply]
          simp [Complex.real_smul]
          ring
        rw [hsmul, hu x hx, smul_zero] }
  -- `Xsub` is closed in `WeightedC DX h`, hence complete
  have hX_closed : IsClosed (Xsub : Set (WeightedC DX h)) := by
    have heq : (Xsub : Set (WeightedC DX h)) =
        ⋂ x : Ω, {u : WeightedC DX h | constCoeffOpI P u.toFun x.1 = 0} := by
      ext u
      simp [Xsub]
    rw [heq]
    refine isClosed_iInter fun x => ?_
    refine isClosed_eq ?_ continuous_const
    -- Continuity of `u ↦ constCoeffOpI P u.toFun x.1`
    refine continuous_finsetSum _ fun α hα => continuous_const.mul ?_
    have hdeg : (α.sum fun _ k => k) ≤ h := (MvPolynomial.le_totalDegree hα).trans hh
    -- `u ↦ multiPartialDeriv α u.toFun x.1` is Lipschitz
    rw [Metric.continuous_iff]
    intro u ε hε
    set C : ℝ := (DX.w x.1)⁻¹ * ∏ i : Fin (α.sum fun _ k => k), ‖multiIndexBasisTuple α i‖
    have hC_nn : 0 ≤ C := mul_nonneg (inv_nonneg.mpr (DX.w_pos x.1).le)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    refine ⟨ε / (C + 1), by positivity, fun v hv => ?_⟩
    rw [dist_eq_norm] at hv ⊢
    unfold multiPartialDeriv
    have hsub : iteratedFDeriv ℝ (α.sum fun _ k => k) v.toFun x.1 (multiIndexBasisTuple α) -
        iteratedFDeriv ℝ (α.sum fun _ k => k) u.toFun x.1 (multiIndexBasisTuple α) =
        iteratedFDeriv ℝ (α.sum fun _ k => k) (v - u).toFun x.1 (multiIndexBasisTuple α) := by
      have h1 : (v - u).toFun = v.toFun + (-u).toFun := rfl
      rw [h1, WeightedC.iteratedFDeriv_add_on (u := v) (v := -u) hdeg x.2,
        show (-u).toFun = -u.toFun from rfl, WeightedC.iteratedFDeriv_neg_on,
        add_apply, neg_apply, sub_eq_add_neg]
    rw [hsub]
    have hle1 := (iteratedFDeriv ℝ (α.sum fun _ k => k) (v - u).toFun x.1).le_opNorm
      (multiIndexBasisTuple α)
    have hle2 := WeightedC.norm_iteratedFDeriv_le (v - u) hdeg x.2
    calc ‖iteratedFDeriv ℝ (α.sum fun _ k => k) (v - u).toFun x.1 (multiIndexBasisTuple α)‖
        ≤ ‖iteratedFDeriv ℝ (α.sum fun _ k => k) (v - u).toFun x.1‖ *
            ∏ i, ‖multiIndexBasisTuple α i‖ := hle1
      _ ≤ ((DX.w x.1)⁻¹ * ‖v - u‖) * ∏ i, ‖multiIndexBasisTuple α i‖ := by gcongr
      _ = C * ‖v - u‖ := by dsimp only [C]; ring
      _ ≤ (C + 1) * ‖v - u‖ := by nlinarith [norm_nonneg (v - u)]
      _ < (C + 1) * (ε / (C + 1)) := by gcongr
      _ = ε := by field_simp [show (C + 1 : ℝ) ≠ 0 by linarith]
  have : CompleteSpace Xsub := hX_closed.completeSpace_coe
  -- Restriction map `T : Xsub →ₗ[ℝ] WeightedC DY (h + 1)`
  have hT_mem : ∀ u : Xsub,
      let vfun : EuclideanSpace ℝ (Fin n) → ℂ :=
        fun x => if x ∈ Metric.ball x₀ r then u.1.toFun x else 0
      ContDiffOn ℝ (h + 1 : ℕ) vfun (Metric.ball x₀ r) ∧
        BddAbove (weightedJet DY (h + 1) vfun '' Metric.ball x₀ r) := by
    intro u
    have hu_h1 : ContDiffOn ℝ (h + 1 : ℕ) u.1.toFun Ω := hreg u.1.toFun u.1.contDiffOn u.2
    let vfun : EuclideanSpace ℝ (Fin n) → ℂ :=
      fun x => if x ∈ Metric.ball x₀ r then u.1.toFun x else 0
    have hv_eq : ∀ x ∈ Metric.ball x₀ r, vfun x = u.1.toFun x := fun x hx =>
      ite_eq_left_iff.mpr fun hm => absurd hx hm
    have hv_cd : ContDiffOn ℝ (h + 1 : ℕ) vfun (Metric.ball x₀ r) :=
      (hu_h1.mono hball_sub).congr hv_eq
    refine ⟨hv_cd, ?_⟩
    -- Continuous on compact `closedBall x₀ r ⊆ Ω`, hence bounded on `ball x₀ r`
    have hcont_jet : ContinuousOn (weightedJet DY (h + 1) u.1.toFun) (Metric.closedBall x₀ r) := by
      unfold weightedJet
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun j hj => ?_)
      have hjk : j ≤ h + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcd := hu_h1.continuousOn_iteratedFDerivWithin
        (show (j : WithTop ℕ∞) ≤ ((h + 1 : ℕ) : WithTop ℕ∞) by exact_mod_cast hjk) hΩ.uniqueDiffOn
      exact ((hcd.mono hcl_sub).congr fun x hx =>
        (iteratedFDerivWithin_of_isOpen j hΩ (hcl_sub hx)).symm).norm
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r).bddAbove_image hcont_jet
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have heq : vfun =ᶠ[𝓝 x] u.1.toFun := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact hv_eq y hy
    have hjet_eq : weightedJet DY (h + 1) vfun x = weightedJet DY (h + 1) u.1.toFun x := by
      unfold weightedJet
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    rw [hjet_eq]
    exact hM ⟨x, Metric.ball_subset_closedBall hx, rfl⟩
  let T : Xsub →ₗ[ℝ] WeightedC DY (h + 1) :=
    { toFun := fun u =>
        { toFun := fun x => if x ∈ Metric.ball x₀ r then u.1.toFun x else 0
          eq_zero_outside := fun x hx => ite_eq_right_iff.mpr fun hm => absurd hm hx
          contDiffOn := (hT_mem u).1
          bdd := (hT_mem u).2 }
      map_add' := fun u v => by
        ext x hx
        have hxb : x ∈ Metric.ball x₀ r := hx
        change (if x ∈ Metric.ball x₀ r then u.1.toFun x + v.1.toFun x else 0) =
          (if x ∈ Metric.ball x₀ r then u.1.toFun x else 0) +
          (if x ∈ Metric.ball x₀ r then v.1.toFun x else 0)
        simp [hxb]
      map_smul' := fun c u => by
        ext x hx
        have hxb : x ∈ Metric.ball x₀ r := hx
        change (if x ∈ Metric.ball x₀ r then c • u.1.toFun x else 0) =
          c • (if x ∈ Metric.ball x₀ r then u.1.toFun x else 0)
        simp [hxb] }
  -- Closed graph theorem: `T` is continuous
  have hT_cont : Continuous T := by
    refine T.continuous_of_seq_closed_graph fun u x y hux hTy => ?_
    ext z hz
    have hzb : z ∈ Metric.ball x₀ r := hz
    -- `u m → x` in `Xsub` implies `(u m).1.toFun z → x.1.toFun z`
    have h1 : Tendsto (fun m => (u m).1.toFun z) atTop (𝓝 (x.1.toFun z)) := by
      rw [Metric.tendsto_atTop] at hux ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hux (DX.w z * ε) (mul_pos (DX.w_pos z) hε)
      refine ⟨N, fun m hm => ?_⟩
      rw [dist_eq_norm]
      have hsub : (u m).1.toFun z - x.1.toFun z = (u m - x).1.toFun z := rfl
      rw [hsub]
      have hle := WeightedC.norm_apply_le (u m - x).1 (hball_sub hzb)
      have hlt : ‖(u m - x).1‖ < DX.w z * ε := by simpa [dist_eq_norm] using hN m hm
      calc ‖(u m - x).1.toFun z‖
          ≤ (DX.w z)⁻¹ * ‖(u m - x).1‖ := hle
        _ < (DX.w z)⁻¹ * (DX.w z * ε) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr (DX.w_pos z))
        _ = ε := by field_simp [(DX.w_pos z).ne']
    -- `T (u m) → y` in `Y` implies `(T (u m)).toFun z → y.toFun z`
    have h2 : Tendsto (fun m => (u m).1.toFun z) atTop (𝓝 (y.toFun z)) := by
      rw [Metric.tendsto_atTop] at hTy ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hTy ε hε
      refine ⟨N, fun m hm => ?_⟩
      rw [dist_eq_norm]
      have hsub : (u m).1.toFun z - y.toFun z = (T (u m) - y).toFun z := by
        change (u m).1.toFun z - y.toFun z =
          (if z ∈ Metric.ball x₀ r then (u m).1.toFun z else 0) + -y.toFun z
        simp [hzb, sub_eq_add_neg]
      rw [hsub]
      have hle := WeightedC.norm_apply_le (T (u m) - y) hz
      rw [show DY.w z = 1 from rfl, inv_one, one_mul] at hle
      have hlt : ‖T (u m) - y‖ < ε := by simpa [dist_eq_norm] using hN m hm
      exact hle.trans_lt hlt
    have heq := tendsto_nhds_unique h2 h1
    change y.toFun z = if z ∈ Metric.ball x₀ r then x.1.toFun z else 0
    simp [hzb, heq]
  -- Operator bound `‖T u‖ ≤ K * ‖u‖`
  let TCLM : Xsub →L[ℝ] WeightedC DY (h + 1) := ⟨T, hT_cont⟩
  set K : ℝ := ‖TCLM‖
  have hK_nn : 0 ≤ K := norm_nonneg TCLM
  -- Now test on plane-wave solutions `x ↦ exp (-i (x - x₀) · s)` for `s = σ + i τ ∈ N(P)`
  intro M
  set R : ℝ := Real.sqrt n * K * Real.exp (max M 0 ^ 2 / 4) + 1
  refine ⟨R, fun σ τ hs hσ => ?_⟩
  by_contra hlt
  push Not at hlt
  set s : Fin n → ℂ := fun j => (σ j : ℂ) + Complex.I * (τ j : ℂ)
  -- Build the plane-wave element `u_s ∈ Xsub`
  let ufw : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x => if x ∈ Ω then planeWave x₀ s x else 0
  have hufw_eq : ∀ x ∈ Ω, ufw x = planeWave x₀ s x := fun x hx =>
    ite_eq_left_iff.mpr fun hm => absurd hx hm
  have hufw_cd : ContDiffOn ℝ h ufw Ω :=
    ((contDiff_planeWave x₀ s).contDiffOn.of_le (by simp)).congr hufw_eq
  have hufw_deriv : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin n)), x ∈ Ω →
      iteratedFDeriv ℝ j ufw x = iteratedFDeriv ℝ j (planeWave x₀ s) x := by
    intro j x hx
    have heq : ufw =ᶠ[𝓝 x] planeWave x₀ s := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hufw_eq y hy
    exact (heq.iteratedFDeriv ℝ j).self_of_nhds
  set S_h : ℝ := ∑ j ∈ Finset.range (h + 1), ‖phaseMap s‖ ^ j
  have hSh_pos : 0 < S_h := by
    have h0 : (1 : ℝ) ≤ S_h := by
      have hmem : (0 : ℕ) ∈ Finset.range (h + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ h)
      simpa using Finset.single_le_sum (f := fun j => ‖phaseMap s‖ ^ j)
        (fun j _ => pow_nonneg (norm_nonneg _) j) hmem
    linarith
  have hjet_X_le : ∀ x ∈ Ω, weightedJet DX h ufw x ≤ S_h * Real.exp (‖τ‖ ^ 2 / 4) := by
    intro x hx
    unfold weightedJet
    have hsum_le : ∑ j ∈ Finset.range (h + 1), ‖iteratedFDeriv ℝ j ufw x‖ ≤
        S_h * Real.exp ⟪x - x₀, τ⟫ := by
      calc ∑ j ∈ Finset.range (h + 1), ‖iteratedFDeriv ℝ j ufw x‖
          = ∑ j ∈ Finset.range (h + 1), ‖iteratedFDeriv ℝ j (planeWave x₀ s) x‖ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hufw_deriv j x hx]
        _ ≤ ∑ j ∈ Finset.range (h + 1), (‖phaseMap s‖ ^ j * ‖planeWave x₀ s x‖) :=
              Finset.sum_le_sum fun j _ => norm_iteratedFDeriv_planeWave_le x₀ s j x
        _ = S_h * Real.exp ⟪x - x₀, τ⟫ := by
              rw [← Finset.sum_mul, norm_planeWave]
    have hquad : -‖x - x₀‖ ^ 2 + ⟪x - x₀, τ⟫ ≤ ‖τ‖ ^ 2 / 4 := by
      have hcs : ⟪x - x₀, τ⟫ ≤ ‖x - x₀‖ * ‖τ‖ := real_inner_le_norm (x - x₀) τ
      nlinarith [sq_nonneg (‖x - x₀‖ - ‖τ‖ / 2)]
    calc DX.w x * ∑ j ∈ Finset.range (h + 1), ‖iteratedFDeriv ℝ j ufw x‖
        ≤ Real.exp (-‖x - x₀‖ ^ 2) * (S_h * Real.exp ⟪x - x₀, τ⟫) := by
            exact mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = S_h * Real.exp (-‖x - x₀‖ ^ 2 + ⟪x - x₀, τ⟫) := by
            rw [Real.exp_add]; ring
      _ ≤ S_h * Real.exp (‖τ‖ ^ 2 / 4) := by
            gcongr
  let u_X : WeightedC DX h :=
    { toFun := ufw
      eq_zero_outside := fun x hx => ite_eq_right_iff.mpr fun hm => absurd hm hx
      contDiffOn := hufw_cd
      bdd := ⟨S_h * Real.exp (‖τ‖ ^ 2 / 4), by rintro _ ⟨x, hx, rfl⟩; exact hjet_X_le x hx⟩ }
  have hu_sol : u_X ∈ Xsub := by
    intro x hx
    have heq : u_X.toFun =ᶠ[𝓝 x] planeWave x₀ s := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hufw_eq y hy
    have hop_eq : constCoeffOpI P u_X.toFun x = constCoeffOpI P (planeWave x₀ s) x := by
      unfold constCoeffOpI multiPartialDeriv
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [(heq.iteratedFDeriv ℝ (α.sum fun _ k => k)).self_of_nhds]
    rw [hop_eq, constCoeffOpI_planeWave, hs, zero_mul]
  let u_sub : Xsub := ⟨u_X, hu_sol⟩
  have hu_norm_le : ‖u_sub‖ ≤ S_h * Real.exp (‖τ‖ ^ 2 / 4) :=
    WeightedC.norm_le_of_forall (mul_nonneg hSh_pos.le (Real.exp_pos _).le) hjet_X_le
  -- Lower bound on `‖TCLM u_sub‖` evaluated at `x₀ ∈ ball x₀ r`
  have hY_ge : ‖phaseMap s‖ * S_h ≤ ‖TCLM u_sub‖ := by
    have hx₀_ball : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
    have hle_norm : weightedJet DY (h + 1) (TCLM u_sub).toFun x₀ ≤ ‖TCLM u_sub‖ :=
      WeightedC.weightedJet_le_norm (TCLM u_sub) hx₀_ball
    have heq_x₀ : (TCLM u_sub).toFun =ᶠ[𝓝 x₀] planeWave x₀ s := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with y hy
      change (if y ∈ Metric.ball x₀ r then ufw y else 0) = planeWave x₀ s y
      rw [ite_eq_left_iff.mpr (fun hm => absurd hy hm), hufw_eq y (hball_sub hy)]
    have hjet_ge : ‖phaseMap s‖ * S_h ≤ weightedJet DY (h + 1) (TCLM u_sub).toFun x₀ := by
      unfold weightedJet
      change 1 * ∑ j ∈ Finset.range (h + 2), ‖iteratedFDeriv ℝ j (TCLM u_sub).toFun x₀‖ ≥ _
      rw [one_mul]
      have hpw0 : ‖planeWave x₀ s x₀‖ = 1 := by
        rw [norm_planeWave, sub_self, inner_zero_left, Real.exp_zero]
      have hterm_ge : ∀ j ∈ Finset.range (h + 2),
          ‖phaseMap s‖ ^ j ≤ ‖iteratedFDeriv ℝ j (TCLM u_sub).toFun x₀‖ := by
        intro j _
        rw [(heq_x₀.iteratedFDeriv ℝ j).self_of_nhds]
        simpa [hpw0] using norm_iteratedFDeriv_planeWave_ge x₀ s j x₀
      calc ‖phaseMap s‖ * S_h
          = ∑ j ∈ Finset.range (h + 1), ‖phaseMap s‖ ^ (j + 1) := by
              dsimp only [S_h]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 1 + ∑ j ∈ Finset.range (h + 1), ‖phaseMap s‖ ^ (j + 1) := by linarith
        _ = ∑ j ∈ Finset.range (h + 2), ‖phaseMap s‖ ^ j := by
              rw [Finset.sum_range_succ' (fun j => ‖phaseMap s‖ ^ j) (h + 1), pow_zero, add_comm]
        _ ≤ ∑ j ∈ Finset.range (h + 2), ‖iteratedFDeriv ℝ j (TCLM u_sub).toFun x₀‖ :=
              Finset.sum_le_sum hterm_ge
    exact hjet_ge.trans hle_norm
  -- Combine `‖phaseMap s‖ * S_h ≤ ‖TCLM u_sub‖ ≤ K * ‖u_sub‖ ≤ K * S_h * exp (‖τ‖² / 4)`
  have hphase_le : ‖phaseMap s‖ ≤ K * Real.exp (‖τ‖ ^ 2 / 4) := by
    have h1 : ‖phaseMap s‖ * S_h ≤ K * (S_h * Real.exp (‖τ‖ ^ 2 / 4)) := by
      calc ‖phaseMap s‖ * S_h ≤ ‖TCLM u_sub‖ := hY_ge
        _ ≤ K * ‖u_sub‖ := TCLM.le_opNorm u_sub
        _ ≤ K * (S_h * Real.exp (‖τ‖ ^ 2 / 4)) := mul_le_mul_of_nonneg_left hu_norm_le hK_nn
    have h2 : ‖phaseMap s‖ * S_h ≤ (K * Real.exp (‖τ‖ ^ 2 / 4)) * S_h := by linarith
    exact le_of_mul_le_mul_right h2 hSh_pos
  -- Relate `‖σ‖` to `‖phaseMap s‖`: `‖σ‖ ≤ √n * ‖phaseMap s‖`
  have hσ_le : ‖σ‖ ≤ Real.sqrt n * ‖phaseMap s‖ := by
    have hsq : ‖σ‖ ^ 2 ≤ (n : ℝ) * ‖phaseMap s‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ j : Fin n, ‖σ j‖ ^ 2 ≤ ‖phaseMap s‖ ^ 2 := by
        intro j
        have h1 : ‖σ j‖ ≤ ‖s j‖ := by
          rw [Real.norm_eq_abs]
          have hre : (s j).re = σ j := by simp [s]
          rw [← hre]
          exact Complex.abs_re_le_norm (s j)
        have h2 : ‖s j‖ = ‖phaseMap s (EuclideanSpace.single j (1 : ℝ))‖ := by
          rw [phaseMap_single, norm_mul, norm_neg, Complex.norm_I, one_mul]
        have h3 : ‖phaseMap s (EuclideanSpace.single j (1 : ℝ))‖ ≤ ‖phaseMap s‖ := by
          have := (phaseMap s).le_opNorm (EuclideanSpace.single j (1 : ℝ))
          simpa using this
        have h13 : ‖σ j‖ ≤ ‖phaseMap s‖ := h1.trans (h2.trans_le h3)
        exact pow_le_pow_left₀ (norm_nonneg _) h13 2
      calc ∑ j : Fin n, ‖σ j‖ ^ 2
          ≤ ∑ _j : Fin n, ‖phaseMap s‖ ^ 2 := Finset.sum_le_sum fun j _ => hcoord j
        _ = (n : ℝ) * ‖phaseMap s‖ ^ 2 := by simp
    have hsqrt : Real.sqrt (‖σ‖ ^ 2) ≤ Real.sqrt ((n : ℝ) * ‖phaseMap s‖ ^ 2) :=
      Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  -- Contradict `R ≤ ‖σ‖` since `‖τ‖ < M ≤ max M 0`
  have hτ_sq : ‖τ‖ ^ 2 ≤ max M 0 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hlt.le.trans (le_max_left M 0)) 2
  have hexp_le : Real.exp (‖τ‖ ^ 2 / 4) ≤ Real.exp (max M 0 ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by linarith)
  have hfinal : ‖σ‖ ≤ Real.sqrt n * K * Real.exp (max M 0 ^ 2 / 4) := by
    calc ‖σ‖ ≤ Real.sqrt n * ‖phaseMap s‖ := hσ_le
      _ ≤ Real.sqrt n * (K * Real.exp (‖τ‖ ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left hphase_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt n * (K * Real.exp (max M 0 ^ 2 / 4)) := by gcongr
      _ = Real.sqrt n * K * Real.exp (max M 0 ^ 2 / 4) := by ring
  linarith

/-- **Necessary condition for hypoelliptic polynomials**
(`Hypoelliptic-Necessary-Condition`, A. Friedman, *Foundations of Modern Analysis*, §4.7,
Theorem 4.7.3, necessary direction (ii), printed p. 147).
If `P ∈ ℂ[z₁, …, zₙ]` is hypoelliptic on a nonempty open set `Ω ⊆ ℝⁿ`, then along complex zeros
`s = σ + i τ` of `P`, `‖τ‖ → ∞` whenever `‖σ‖ → ∞`.

Comparison with the source's wording:
* Friedman states Theorem 4.7.3 as an equivalence between hypoellipticity and four algebraic
  conditions (i)–(iv) (Hörmander's theorem), explicitly noting that the full proof is beyond the
  scope of the book and proving only the necessity of condition (ii) as a corollary of
  Theorem 4.7.4. This theorem formalizes exactly that proved direction. -/
theorem hypoelliptic_implies_complexZeroTendstoIm {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hhypo : IsHypoellipticOn P Ω) :
    ComplexZeroTendstoIm P :=
  hypoelliptic_necessary_of_regularity P hΩ hΩne le_rfl fun u hu hsol =>
    (hhypo u hu hsol).of_le (by simp)

end

end AnalysisBase.FunctionalAnalysis
