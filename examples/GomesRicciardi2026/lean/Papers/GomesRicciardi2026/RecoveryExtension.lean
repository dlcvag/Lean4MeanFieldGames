/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryGlue
import Papers.GomesRicciardi2026.RelaxedSmooth
import Papers.GomesRicciardi2026.RelaxedForms

/-!
# The extended pair of `lem:regularization2` (packet P6): the theorem P7 consumes

Record: `docs/proposals/GR-RECOVERY-1.md`. The definitions are new and
internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28).

For `(v, α) ∈ 𝒦` (an admissible `RelaxedData`), `δ > 0` and `λ` with `λ + H(y, ∇u_T(y)) ≤ 0` on `Ω`
(the paper's `lambdachoice`), the extended pair is, in the shifted time `s = t + 2ε`, `δ = 4ε`
(`s ∈ (0, T + δ)`; the paper's `t ∈ (-2ε, T+2ε)`), on the expanded box
`U = ∏ (2aᵢ - bᵢ, 2bᵢ - aᵢ)`:

* `v̄ = foldFun a b (glueFun T λ u_T v)`, `ᾱ = foldFun a b (glueAlpha T α)`,
  `ḡ = foldGrad a b (glueGrad T u_T g)`, `H̄ = foldHam a b H`, `ū_T - δλ = (u_T - δλ) ∘ fold`.

`recovery_extension` collects, for the pair, what the mollification step P7 uses:

1. **the inequality** `eq:distrib` (`HJIneq` on `U` with `H̄`, terminal datum `ū_T - δλ`), for every
   nonnegative test, not necessarily vanishing on `∂U`;
2. **integrability and `L^p` membership**: `v̄ ∈ L¹`, `ᾱ ∈ L^{q'}`, `ḡᵢ ∈ L^r`, on `(0,T+δ) × U`;
3. **the pair on `Q_T` is the original pair** (almost everywhere);
4. **the norms**: `∫ |ᾱ|^p = 3^N ∫_{Q_T} |α|^p` and
   `∫ |ḡᵢ|^p = 3^N (∫_{Q_T} |gᵢ|^p + ∫_{strip} |∂ᵢ u_T|^p)`, with the strip term at most
   `δ · |Ω| · M^p`: the constants do not depend on `ε`.

What is *not* here: the identification of `ḡ` as the weak spatial gradient of `v̄` on the open
cylinder (it is `RecoveryGradient.lean`) and the BV structure of the extension (for the traces of
P8). See the proposal.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open AnalysisBase.Domains (boxFold boxFoldSign boxCellMap boxCellSign expandedBox)

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-! ### The data `u_T` and `H(·, ∇u_T)` -/

theorem uT_integrable (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    Integrable uT (boxMeasure a b) := by
  have hK : IsCompact (boxClosed a b) := by rw [boxClosed_eq_Icc]; exact isCompact_Icc
  have h := hp.uT_c1.continuousOn.integrableOn_compact (μ := volume) hK
  exact h.mono_set (boxOpen_subset a b)

/-- `∇u_T` is bounded on `Ω` (`u_T ∈ C¹(Ω̄)`, `item1`). -/
theorem uT_gradient_bound (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ M : ℝ, ∀ y ∈ boxOpen a b, ∀ i, |gradField uT y i| ≤ M := by
  obtain ⟨x₀, -, -, hgrad⟩ := exists_terminalDatum hp
  have hT := hp.time_pos
  refine ⟨‖x₀‖, fun y hy i => ?_⟩
  have hz : ((T / 2, y) : SpaceTime N) ∈ cylinder a b T := ⟨⟨by linarith, by linarith⟩, hy⟩
  rw [← hgrad _ hz]
  exact x₀.abs_grad_le _ i

theorem vnorm_le_sqrt_of_abs_le {p : Point N} {M : ℝ} (h : ∀ i, |p i| ≤ M) :
    vnorm p ≤ Real.sqrt ((N : ℝ) * (M * M)) := by
  unfold vnorm
  refine Real.sqrt_le_sqrt ?_
  have : ∀ i : Fin N, p i * p i ≤ M * M := fun i => by
    have := h i
    nlinarith [abs_nonneg (p i), sq_abs (p i)]
  calc p ⬝ p = ∑ i, p i * p i := rfl
    _ ≤ ∑ _i : Fin N, M * M := Finset.sum_le_sum fun i _ => this i
    _ = (N : ℝ) * (M * M) := by simp

/-- `H(y, ∇u_T(y))` is bounded on `Ω` (the growth `item2`): the paper's `‖H(·,∇u_T)‖_∞` of
`lambdachoice` is finite. -/
theorem uT_hamiltonian_bound (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ B : ℝ, ∀ y ∈ boxOpen a b, |H y (gradField uT y)| ≤ B := by
  obtain ⟨M, hM⟩ := uT_gradient_bound hp
  set R : ℝ := Real.sqrt ((N : ℝ) * (M * M)) with hR
  refine ⟨C * (R ^ r + 1) + C, fun y hy => ?_⟩
  obtain ⟨hlo, hup⟩ := hp.H_growth y hy (gradField uT y)
  have hC := hp.C_pos
  have h0 : 0 ≤ vnorm (gradField uT y) ^ r := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hv : vnorm (gradField uT y) ^ r ≤ R ^ r :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) (vnorm_le_sqrt_of_abs_le (hM y hy))
      (by linarith [hp.r_gt])
  have hlo' : -C ≤ H y (gradField uT y) := by
    have : 0 ≤ C⁻¹ * vnorm (gradField uT y) ^ r := mul_nonneg (inv_nonneg.mpr hC.le) h0
    linarith
  have hup' : H y (gradField uT y) ≤ C * (R ^ r + 1) := by
    calc H y (gradField uT y) ≤ C * (vnorm (gradField uT y) ^ r + 1) := hup
      _ ≤ C * (R ^ r + 1) := by gcongr
  have hR0 : 0 ≤ C * (R ^ r + 1) := by
    have : 0 ≤ R ^ r := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    positivity
  rw [abs_le]
  constructor <;> linarith

/-- `∇u_T` is continuous on the open box. -/
theorem uT_gradient_continuousOn (hp : Hypothesis a b T H Hp f m0 j uT q r C) (i : Fin N) :
    ContinuousOn (fun y => gradField uT y i) (boxOpen a b) := by
  obtain ⟨x₀, -, -, hgrad⟩ := exists_terminalDatum hp
  have hT := hp.time_pos
  have hmem : ∀ y ∈ boxOpen a b, ((T / 2, y) : SpaceTime N) ∈ cylinder a b T :=
    fun y hy => ⟨⟨by linarith, by linarith⟩, hy⟩
  have hc : ContinuousOn (fun y => x₀.grad (T / 2, y) i) (boxOpen a b) :=
    ((x₀.continuousOn_der_apply (0, Pi.single i 1)).mono
      (cylinder_subset_closedCylinder a b T)).comp
      (continuous_const.prodMk continuous_id).continuousOn hmem
  refine hc.congr fun y hy => ?_
  rw [← hgrad _ (hmem y hy)]

theorem uT_hamiltonian_measurable (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    AEStronglyMeasurable (fun y => H y (gradField uT y)) (boxMeasure a b) := by
  have hg : ContinuousOn (fun y => gradField uT y) (boxOpen a b) :=
    continuousOn_pi.mpr fun i => uT_gradient_continuousOn hp i
  have hc : ContinuousOn (fun y => H y (gradField uT y)) (boxOpen a b) :=
    hp.H_continuous.comp (continuousOn_id.prodMk hg) (fun y hy => ⟨hy, mem_univ _⟩)
  exact hc.aestronglyMeasurable (AnalysisBase.Domains.measurableSet_boxOpen a b)

/-- **The choice of `λ`** (`lambdachoice`, 1514): `λ + H(y, ∇u_T(y)) ≤ 0` on `Ω`, with `λ < 0`
whenever `H(·,∇u_T)` is bounded below by `-1` (always possible to ask `λ` negative). -/
theorem exists_lambda (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ lam : ℝ, lam < 0 ∧ ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0 := by
  obtain ⟨B, hB⟩ := uT_hamiltonian_bound hp
  refine ⟨-(|B| + 1), by linarith [abs_nonneg B], fun y hy => ?_⟩
  have := (abs_le.1 (hB y hy)).2
  linarith [le_abs_self B]

/-! ### The glued pair: integrability and `L^p` -/

theorem ae_lt_cyl (a b : Point N) (T : ℝ) : ∀ᵐ z ∂(cylMeasure a b T), z.1 < T := by
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
  exact hz.1.2

theorem ae_mem_strip (a b : Point N) (T δ : ℝ) :
    ∀ᵐ z ∂(stripMeasure a b T δ), z ∈ Ico T (T + δ) ×ˢ boxOpen a b := by
  rw [stripMeasure_eq]
  exact ae_restrict_mem (measurableSet_Ico.prod (AnalysisBase.Domains.measurableSet_boxOpen a b))

/-- The glued function is integrable on `(0, T+δ) × Ω`. -/
theorem glueFun_integrable {δ lam : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ)
    (huT : Integrable uT (boxMeasure a b)) {v : SpaceTime N → ℝ}
    (hv : Integrable v (cylMeasure a b T)) :
    Integrable (glueFun T lam uT v) (cylMeasure a b (T + δ)) := by
  rw [cylMeasure_add_strip hT hδ, integrable_add_measure]
  refine ⟨hv.congr (by filter_upwards [ae_lt_cyl a b T] with z hz; simp [glueFun, hz]), ?_⟩
  have h1 : Integrable (fun z : SpaceTime N => uT z.2) (stripMeasure a b T δ) := huT.comp_snd _
  have h2 : Integrable (fun z : SpaceTime N => lam * (T - z.1)) (stripMeasure a b T δ) := by
    refine Integrable.mono' (integrable_const (|lam| * δ)) ?_ ?_
    · exact (continuous_const.mul (continuous_const.sub continuous_fst)).aestronglyMeasurable
    · filter_upwards [ae_mem_strip a b T δ] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      rw [abs_le]
      constructor <;> linarith [hz.1.1, hz.1.2]
  exact (h1.add h2).congr (by
    filter_upwards [ae_mem_strip a b T δ] with z hz
    simp [glueFun, not_lt.2 hz.1.1])

/-- The glued source is in `L^p(0, T+δ) × Ω` (it is zero on the strip). -/
theorem glueAlpha_memLp {δ : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ) {p : ENNReal} {α : SpaceTime N → ℝ}
    (hα : MemLp α p (cylMeasure a b T)) :
    MemLp (glueAlpha T α) p (cylMeasure a b (T + δ)) := by
  rw [cylMeasure_add_strip hT hδ]
  refine MemLp.add_measure (hα.ae_eq (by
    filter_upwards [ae_lt_cyl a b T] with z hz; simp [glueAlpha, hz])) ?_
  exact (memLp_const (0 : ℝ)).ae_eq (by
    filter_upwards [ae_mem_strip a b T δ] with z hz
    simp [glueAlpha, not_lt.2 hz.1.1])

/-- The glued gradient is in `L^p`, componentwise (`∇u_T` is bounded and continuous on `Ω`). -/
theorem glueGrad_memLp (hp : Hypothesis a b T H Hp f m0 j uT q r C) {δ : ℝ} (hδ : 0 ≤ δ)
    {p : ENNReal} {g : SpaceTime N → Point N} (i : Fin N)
    (hg : MemLp (fun z => g z i) p (cylMeasure a b T)) :
    MemLp (fun z => glueGrad T uT g z i) p (cylMeasure a b (T + δ)) := by
  have hT := hp.time_pos
  rw [cylMeasure_add_strip hT hδ]
  refine MemLp.add_measure (hg.ae_eq (by
    filter_upwards [ae_lt_cyl a b T] with z hz; simp [glueGrad, hz])) ?_
  obtain ⟨M, hM⟩ := uT_gradient_bound hp
  have hm : AEStronglyMeasurable (fun y => gradField uT y i) (boxMeasure a b) :=
    (uT_gradient_continuousOn hp i).aestronglyMeasurable
      (AnalysisBase.Domains.measurableSet_boxOpen a b)
  have hm' : AEStronglyMeasurable (fun z : SpaceTime N => gradField uT z.2 i)
      (stripMeasure a b T δ) :=
    hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine (MemLp.of_bound hm' M (by
    filter_upwards [ae_mem_strip a b T δ] with z hz
    rw [Real.norm_eq_abs]; exact hM _ hz.2 i)).ae_eq ?_
  filter_upwards [ae_mem_strip a b T δ] with z hz
  simp [glueGrad, not_lt.2 hz.1.1]

/-! ### The theorem P7 consumes -/

/-- **The extended pair of `lem:regularization2`, step 1** (paper 2354-2410, with 1340-1560).

Let `(v, α) ∈ 𝒦` (an admissible `RelaxedData`), `H` even in each momentum coordinate, `δ > 0` (the
paper's `4ε`) and `λ` with `λ + H(y, ∇u_T(y)) ≤ 0` on `Ω` (`lambdachoice`; exists by
`exists_lambda`). The extended pair (in the shifted time `s = t + 2ε`, on the expanded box `U`)
satisfies:

1. `HJIneq`: `eq:distrib` with `H̄ = H ∘ fold`, the folded gradient and terminal datum
   `(u_T - δλ) ∘ fold`, for every nonnegative test (none has to vanish on `∂U`);
2. `v̄ ∈ L¹`, `ᾱ ∈ L^{q'}`, `ḡᵢ ∈ L^r` on `(0, T+δ) × U`;
3. on the original cylinder the extended pair is the original one;
4. the norms are `3^N` times those of the glued pair, whose norms are those of `(v,α,g)` plus the
   strip term: `∫ |ᾱ|^p = 3^N ∫_{Q_T} |α|^p` and, for the gradient (any exponent),
   `∫ |ḡᵢ|^p = 3^N ∫_{Q_T+δ} |ĝᵢ|^p`; the strip contributes `≤ δ |Ω| M^p` with `M` a bound of
   `|∇u_T|`
   (`uT_gradient_bound`): none of this depends on `ε` except through `δ`. -/
theorem recovery_extension (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) :
    HJIneq (expLo a b) (expHi a b) (T + δ) (foldHam a b H)
      (foldFun a b (glueFun T lam uT d.v)) (foldFun a b (glueAlpha T d.α))
      (foldGrad a b (glueGrad T uT d.g)) (foldTerm a b (fun y => uT y - δ * lam)) ∧
    Integrable (foldFun a b (glueFun T lam uT d.v))
      (cylMeasure (expLo a b) (expHi a b) (T + δ)) ∧
    MemLp (foldFun a b (glueAlpha T d.α)) (ENNReal.ofReal (conjExp q))
      (cylMeasure (expLo a b) (expHi a b) (T + δ)) ∧
    (∀ i, MemLp (fun z => foldGrad a b (glueGrad T uT d.g) z i) (ENNReal.ofReal r)
      (cylMeasure (expLo a b) (expHi a b) (T + δ))) ∧
    (∀ z ∈ cylinder a b T, foldFun a b (glueFun T lam uT d.v) z = d.v z ∧
      foldFun a b (glueAlpha T d.α) z = d.α z ∧ foldGrad a b (glueGrad T uT d.g) z = d.g z) ∧
    (∀ p : ℝ, ∫ z, |foldFun a b (glueFun T lam uT d.v) z| ^ p
        ∂(cylMeasure (expLo a b) (expHi a b) (T + δ)) =
      (3 : ℝ) ^ N * ∫ z, |glueFun T lam uT d.v z| ^ p ∂(cylMeasure a b (T + δ))) := by
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  have hv : Integrable d.v (cylMeasure a b T) := hd.bv.integrable_u
  have hα : MemLp d.α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) := hd.alpha_mem
  have hα1 : Integrable d.α (cylMeasure a b T) := hd.integrable_alpha hp.q_gt
  have huT := uT_integrable hp
  obtain ⟨B, hB⟩ := uT_hamiltonian_bound hp
  have hglue := glue_hjIneq hT hδ hv hα1 huT (uT_hamiltonian_measurable hp) ⟨B, hB⟩ hlam
    hd.hjIneq
  have hvg : Integrable (glueFun T lam uT d.v) (cylMeasure a b (T + δ)) :=
    glueFun_integrable hT hδ.le huT hv
  have hαg : Integrable (glueAlpha T d.α) (cylMeasure a b (T + δ)) :=
    memLp_one_iff_integrable.1 ((glueAlpha_memLp hT hδ.le
      (memLp_one_iff_integrable.2 hα1)))
  have hwg : Integrable (fun y => uT y - δ * lam) (boxMeasure a b) :=
    huT.sub (integrable_const _)
  refine ⟨reflect_hjIneq hab hHe (T' := T + δ) (by linarith) hvg hαg hwg hglue,
    foldFun_integrable hab hvg, foldFun_memLp hab (glueAlpha_memLp hT hδ.le hα),
    fun i => foldGrad_memLp hab (glueGrad_memLp hp hδ.le i (hd.grad_mem i)), ?_, ?_⟩
  · intro z hz
    have hy : z.2 ∈ Icc a b := AnalysisBase.Domains.boxOpen_subset_Icc a b hz.2
    have hf : boxFold a b z.2 = z.2 := AnalysisBase.Domains.boxFold_of_mem_Icc hy
    have hs : ∀ i, boxFoldSign a b z.2 i = 1 := fun i =>
      AnalysisBase.Domains.foldSign1D_of_mem_Icc ⟨hy.1 i, hy.2 i⟩
    have hz1 : z.1 < T := hz.1.2
    refine ⟨?_, ?_, ?_⟩
    · simp [foldFun, glueFun, hf, hz1]
    · simp [foldFun, glueAlpha, hf, hz1]
    · funext i
      simp [foldGrad, glueGrad, hf, hz1, hs i]
  · intro p
    exact foldFun_integral_rpow hab _ p

end GomesRicciardiChallenge

end
