/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import AnalysisBase.Stochastic.BrownianMotion

/-!
# Brownian motion is a Gaussian process with independent increments

Øksendal, *Stochastic Differential Equations*, Section 2.2, lists two basic properties of an
`n`-dimensional Brownian motion `B` started at `x`: (i) `B` is a Gaussian process, and for times
`t₁, …, t_k` the vector `(B_{t₁}, …, B_{t_k})` is multinormal with mean `(x, …, x)` and the
covariance matrix (2.2.7), whose blocks are `min(t_a, t_b) Iₙ`; (ii) `B` has independent
increments (2.2.11). This file proves both for a pre-Brownian motion, whose coordinates
`B · i - x i` are independent real pre-Brownian motions.

The joint Gaussianity comes from Mathlib's `iIndepFun.hasGaussianLaw`: independent Gaussian vectors
are jointly Gaussian. The independence of increments comes from the fact that jointly Gaussian
vectors are independent when they are uncorrelated, `HasGaussianLaw.iIndepFun_of_covariance_eval`,
and the covariances of the coordinates, which are those of (2.2.7).

## Main results

* `AnalysisBase.Stochastic.IsPreBrownianMotion.isGaussianProcess`: `B` is a Gaussian process
  ((2.2.3)).
* `AnalysisBase.Stochastic.IsPreBrownianMotion.covariance_eval_coord`:
  `cov(B_s^{(i)}, B_t^{(j)}) = min(s, t) δ_{ij}`, the entries of (2.2.7).
* `AnalysisBase.Stochastic.IsPreBrownianMotion.hasLaw_multivariateGaussian`: the vector
  `(B_{t_a}^{(i)})_{(a, i)}` has the multinormal law with mean (2.2.6) and covariance (2.2.7).
* `AnalysisBase.Stochastic.IsPreBrownianMotion.hasIndepIncrements`: `B` has independent increments
  ((2.2.11)).
* `AnalysisBase.Stochastic.IsPreBrownianMotion.iIndepFun_eval_increments`: for monotone times,
  `B_{t₀}, B_{t₁} - B_{t₀}, …, B_{t_k} - B_{t_{k-1}}` are independent, (2.2.11) as printed.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- Adding a constant vector to a Gaussian random vector gives a Gaussian random vector. -/
private lemma hasGaussianLaw_add_const {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → E} (hX : HasGaussianLaw X P) (c : E) :
    HasGaussianLaw (fun ω ↦ X ω + c) P where
  aemeasurable := hX.aemeasurable.add_const c
  isGaussian_map := by
    have := hX.isGaussian_map
    have h : (fun ω ↦ X ω + c) = (fun y ↦ y + c) ∘ X := rfl
    rw [h, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable]
    infer_instance

/-- Each coordinate `B t · i` of a pre-Brownian motion has a finite second moment. -/
private lemma memLp_two_coord {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0) (i : Fin n) :
    MemLp (fun ω ↦ B t ω i) 2 P := by
  have hP := hB.isProbabilityMeasure
  have h : MemLp (fun ω ↦ B t ω i - x i) 2 P :=
    ((hB.isPreBrownianReal_coord i).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have e : (fun ω ↦ B t ω i) = (fun ω ↦ B t ω i - x i) + fun _ ↦ x i := by
    funext ω
    simp
  rw [e]
  exact h.add (memLp_const (x i))

/-- Each coordinate `B t · i` of a pre-Brownian motion started at `x` has mean `x i`. -/
private lemma integral_coord {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0) (i : Fin n) :
    ∫ ω, B t ω i ∂P = x i := by
  have hP := hB.isProbabilityMeasure
  have h0 : ∫ ω, (B t ω i - x i) ∂P = 0 := (hB.isPreBrownianReal_coord i).integral_eval t
  rw [integral_sub ((memLp_two_coord hB t i).integrable one_le_two) (integrable_const _)] at h0
  simpa [sub_eq_zero] using h0

/-- Different coordinates of a pre-Brownian motion, at any two times, are independent. -/
private lemma indepFun_coord {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {i j : Fin n} (hij : i ≠ j) (s t : ℝ≥0) :
    IndepFun (fun ω ↦ B s ω i) (fun ω ↦ B t ω j) P := by
  have h := (hB.iIndepFun_coord.indepFun hij).comp (measurable_pi_apply s) (measurable_pi_apply t)
  exact h

/-- The covariance of the coordinates `B_s^{(i)}` and `B_t^{(j)}` of an `n`-dimensional
pre-Brownian motion is `min(s, t)` if `i = j` and `0` otherwise: these are the entries of
Øksendal's covariance matrix (2.2.7). -/
theorem IsPreBrownianMotion.covariance_eval_coord {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (s t : ℝ≥0) (i j : Fin n) :
    cov[fun ω ↦ B s ω i, fun ω ↦ B t ω j; P] = if i = j then min (s : ℝ) t else 0 := by
  have hP := hB.isProbabilityMeasure
  split_ifs with hij
  · subst hij
    have h : cov[fun ω ↦ B s ω i - x i, fun ω ↦ B t ω i - x i; P] = ((min s t : ℝ≥0) : ℝ) :=
      (hB.isPreBrownianReal_coord i).covariance_fun_eval s t
    rw [covariance_sub_const_left ((memLp_two_coord hB s i).integrable one_le_two),
      covariance_sub_const_right ((memLp_two_coord hB t i).integrable one_le_two)] at h
    rw [h, NNReal.coe_min]
  · exact (indepFun_coord hB hij s t).covariance_eq_zero (memLp_two_coord hB s i)
      (memLp_two_coord hB t j)

/-- A coordinate `B_s^{(i)}` is uncorrelated with every coordinate `B_v^{(j)} - B_u^{(j)}` of a
later increment, `s ≤ u ≤ v`. -/
private lemma covariance_coord_increment {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {s u v : ℝ≥0} (hsu : s ≤ u) (huv : u ≤ v) (i j : Fin n) :
    cov[fun ω ↦ B s ω i, fun ω ↦ B v ω j - B u ω j; P] = 0 := by
  have hP := hB.isProbabilityMeasure
  rw [covariance_fun_sub_right (memLp_two_coord hB s i) (memLp_two_coord hB v j)
      (memLp_two_coord hB u j), hB.covariance_eval_coord, hB.covariance_eval_coord]
  split_ifs
  · rw [min_eq_left (NNReal.coe_le_coe.2 (hsu.trans huv)), min_eq_left (NNReal.coe_le_coe.2 hsu),
      sub_self]
  · exact sub_self 0

/-- Coordinates of increments of a pre-Brownian motion over intervals `[r, s]` and `[u, v]` with
`r ≤ s ≤ u ≤ v` are uncorrelated (Øksendal, (2.2.12)). -/
private lemma covariance_increment_increment {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {r s u v : ℝ≥0} (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v)
    (i j : Fin n) :
    cov[fun ω ↦ B s ω i - B r ω i, fun ω ↦ B v ω j - B u ω j; P] = 0 := by
  have hP := hB.isProbabilityMeasure
  have hZ : MemLp (fun ω ↦ B v ω j - B u ω j) 2 P :=
    (memLp_two_coord hB v j).sub (memLp_two_coord hB u j)
  rw [covariance_fun_sub_left (memLp_two_coord hB s i) (memLp_two_coord hB r i) hZ,
    covariance_coord_increment hB hsu huv, covariance_coord_increment hB (hrs.trans hsu) huv,
    sub_self]

/-- An `n`-dimensional pre-Brownian motion is a Gaussian process: for every finite set of times
the joint law of the values of `B` at those times is Gaussian (Øksendal, (2.2.3)). -/
theorem IsPreBrownianMotion.isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) :
    IsGaussianProcess B P := by
  refine ⟨fun I ↦ ?_⟩
  -- the centred coordinate paths, restricted to `I`, are Gaussian
  have hW : ∀ i, HasGaussianLaw (fun ω ↦ I.restrict (fun s ↦ B s ω i - x i)) P := fun i ↦
    (hB.isPreBrownianReal_coord i).isGaussianProcess.hasGaussianLaw I
  -- and independent
  have hmeas : ∀ i : Fin n, Measurable fun f : ℝ≥0 → ℝ ↦ I.restrict (fun s ↦ f s - x i) := by
    intro i
    refine Measurable.of_eval fun s ↦ ?_
    change Measurable fun f : ℝ≥0 → ℝ ↦ f s - x i
    exact (measurable_pi_apply (X := fun _ : ℝ≥0 ↦ ℝ) (s : ℝ≥0)).sub_const _
  have hind : iIndepFun (fun i ω ↦ I.restrict (fun s ↦ B s ω i - x i)) P :=
    hB.iIndepFun_coord.comp (fun i f ↦ I.restrict (fun s ↦ f s - x i)) hmeas
  -- so they are jointly Gaussian
  have hG := hind.hasGaussianLaw hW
  -- assemble the coordinates into vectors of `ℝⁿ`
  let L : (Fin n → I → ℝ) →L[ℝ] (I → EuclideanSpace ℝ (Fin n)) :=
    { toFun y s := WithLp.toLp 2 (fun i ↦ y i s)
      map_add' y z := by
        funext s
        ext i
        simp
      map_smul' c y := by
        funext s
        ext i
        simp }
  have h := hasGaussianLaw_add_const (hG.map L) (fun _ ↦ x)
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  funext s
  ext i
  simp [L]

/-- For times `t₁, …, t_k`, the vector `Z = (B_{t_a}^{(i)})_{(a, i)}` of `ℝ^{k × n}` has the
multinormal law with mean `(x, …, x)` and covariance matrix `min(t_a, t_b) δ_{ij}`
(Øksendal, (2.2.3) with (2.2.6) and (2.2.7)). -/
theorem IsPreBrownianMotion.hasLaw_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {k : ℕ} (t : Fin k → ℝ≥0) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun p : Fin k × Fin n ↦ B (t p.1) ω p.2))
      (multivariateGaussian (WithLp.toLp 2 (fun p : Fin k × Fin n ↦ x p.2))
        (Matrix.of fun p q : Fin k × Fin n ↦ if p.2 = q.2 then min (t p.1 : ℝ) (t q.1) else 0))
      P := by
  have hP := hB.isProbabilityMeasure
  set S : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
    Matrix.of fun p q : Fin k × Fin n ↦ if p.2 = q.2 then min (t p.1 : ℝ) (t q.1) else 0
  -- the coordinates of `Z`
  have hX : ∀ p : Fin k × Fin n, MemLp (fun ω ↦ B (t p.1) ω p.2) 2 P :=
    fun p ↦ memLp_two_coord hB (t p.1) p.2
  have hcov : ∀ p q : Fin k × Fin n,
      cov[fun ω ↦ B (t p.1) ω p.2, fun ω ↦ B (t q.1) ω q.2; P] = S p q := by
    intro p q
    rw [hB.covariance_eval_coord]
    rfl
  -- `Z` is Gaussian
  have hZ : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun p : Fin k × Fin n ↦ B (t p.1) ω p.2))
      P := by
    have h := (hB.isGaussianProcess.comp_right t).hasGaussianLaw Finset.univ
    let L : (↥(Finset.univ : Finset (Fin k)) → EuclideanSpace ℝ (Fin n)) →L[ℝ]
        (Fin k × Fin n → ℝ) :=
      { toFun f p := f ⟨p.1, Finset.mem_univ _⟩ p.2
        map_add' f g := by
          funext p
          simp
        map_smul' c f := by
          funext p
          simp }
    have h3 : HasGaussianLaw (fun ω (p : Fin k × Fin n) ↦ B (t p.1) ω p.2) P :=
      (h.map L).congr (ae_of_all _ fun ω ↦ rfl)
    exact h3.toLp_pi 2
  -- the covariance bilinear form of the law of `Z`
  have hcovZ : ∀ u v : EuclideanSpace ℝ (Fin k × Fin n),
      covarianceBilin (P.map (fun ω ↦ WithLp.toLp 2 (fun p : Fin k × Fin n ↦ B (t p.1) ω p.2)))
        u v = ∑ p, ∑ q, u p * v q * S p q := by
    intro u v
    rw [covarianceBilin_apply_pi hX]
    simp only [hcov]
  -- the matrix `S` is positive semidefinite, being a covariance matrix
  have hS : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun p q ↦ ?_)
      fun u ↦ ?_
    · by_cases h : p.2 = q.2
      · simp [S, h, min_comm]
      · simp [S, h, Ne.symm h]
    · have e : star u ⬝ᵥ S.mulVec u =
          ∑ p, ∑ q, (WithLp.toLp 2 u) p * (WithLp.toLp 2 u) q * S p q := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        ring
      rw [e, ← hcovZ]
      exact covarianceBilin_self_nonneg _
  refine ⟨hZ.aemeasurable, ?_⟩
  have := hZ.isGaussian_map
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian', integral_map hZ.aemeasurable aestronglyMeasurable_id]
    ext p
    simp only [id]
    rw [eval_integral_piLp]
    · simpa using integral_coord hB (t p.1) p.2
    · intro q
      simpa using (hX q).integrable one_le_two
  · ext u v
    rw [hcovZ, covarianceBilin_multivariateGaussian hS]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring

/-- An `n`-dimensional pre-Brownian motion has independent increments: for monotone times
`t₀ ≤ t₁ ≤ ⋯ ≤ t_k` the increments `B_{t₁} - B_{t₀}, …, B_{t_k} - B_{t_{k-1}}` are independent
(Øksendal, (2.2.11)). -/
theorem IsPreBrownianMotion.hasIndepIncrements {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) :
    HasIndepIncrements B P := by
  have hP := hB.isProbabilityMeasure
  intro m t ht
  -- the coordinates of the increments are jointly Gaussian
  have hG : HasGaussianLaw
      (fun ω (a : Fin m) (i : Fin n) ↦ B (t a.succ) ω i - B (t a.castSucc) ω i) P := by
    have h := hB.isGaussianProcess.hasGaussianLaw_increments (t := t)
    refine (h.map (ContinuousLinearMap.piMap fun _ : Fin m ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap)).congr
      (ae_of_all _ fun ω ↦ ?_)
    funext a i
    simp
  -- and uncorrelated across different increments, hence independent
  have hI := hG.iIndepFun_of_covariance_eval
    (X := fun (a : Fin m) (i : Fin n) ω ↦ B (t a.succ) ω i - B (t a.castSucc) ω i) ?_
  · refine (iIndepFun_congr fun a ↦ ae_of_all _ fun ω ↦ ?_).1
      (hI.comp (fun _ y ↦ WithLp.toLp 2 y) fun _ ↦ by fun_prop)
    ext i
    simp
  · intro a b hab i j
    show cov[fun ω ↦ B (t a.succ) ω i - B (t a.castSucc) ω i,
      fun ω ↦ B (t b.succ) ω j - B (t b.castSucc) ω j; P] = 0
    rcases lt_or_gt_of_ne hab with h | h
    · exact covariance_increment_increment hB (ht (Fin.castSucc_le_succ a))
        (ht (Fin.succ_le_castSucc_iff.2 h)) (ht (Fin.castSucc_le_succ b)) i j
    · rw [covariance_comm]
      exact covariance_increment_increment hB (ht (Fin.castSucc_le_succ b))
        (ht (Fin.succ_le_castSucc_iff.2 h)) (ht (Fin.castSucc_le_succ a)) j i

/-- Øksendal's (2.2.11) as printed: for monotone times `t₀ ≤ t₁ ≤ ⋯ ≤ t_k`, the random vectors
`B_{t₀}, B_{t₁} - B_{t₀}, …, B_{t_k} - B_{t_{k-1}}` are independent. -/
theorem IsPreBrownianMotion.iIndepFun_eval_increments {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {k : ℕ} {t : Fin (k + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun i ω ↦ if i = 0 then B (t 0) ω else B (t i) ω - B (t (i - 1)) ω) P := by
  -- the times `0 ≤ t₀ ≤ t₁ ≤ ⋯ ≤ t_k`
  set t' : Fin (k + 1 + 1) → ℝ≥0 := Fin.cons 0 t
  have ht' : Monotone t' := by
    refine Fin.monotone_iff_le_succ.2 fun a ↦ ?_
    cases a using Fin.cases with
    | zero => simp [t']
    | succ j => simpa [t'] using ht (Fin.castSucc_le_succ j)
  -- the increments of `B` over these times, the first shifted by `x`
  have h1 := (hB.hasIndepIncrements (k + 1) t' ht').comp
    (fun (a : Fin (k + 1)) (v : EuclideanSpace ℝ (Fin n)) ↦ v + if a = 0 then x else 0)
    (fun _ ↦ measurable_add_const _)
  refine (iIndepFun_congr fun a ↦ ?_).1 h1
  cases a using Fin.cases with
  | zero =>
    filter_upwards [hB.ae_eq_start] with ω hω
    simp [t', hω]
  | succ j =>
    refine ae_of_all _ fun ω ↦ ?_
    have hj : (j.succ - 1 : Fin (k + 1)) = j.castSucc := Fin.ext (by simp [Fin.coe_sub_one])
    simp [t', hj]

end AnalysisBase.Stochastic
