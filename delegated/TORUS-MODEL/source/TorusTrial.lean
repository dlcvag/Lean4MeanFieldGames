/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Young

/-!
# Torus model trial

Compiled evidence comparing periodic Euclidean representatives with `UnitAddTorus`.
All declarations are provisional experiments, not public Sobolev definitions or a model decision.
The coordinate-space sibling supplied the periodicity/IBP design; proofs use current Mathlib.
See `docs/TORUS_TRIAL.md` for scope, provenance and unproved follow-up interfaces.
-/

open MeasureTheory Set
open scoped ENNReal Convolution ContDiff

namespace AnalysisBase.Domains

/-- Normalized product Haar measure; kept explicit to avoid local volume conventions. -/
noncomputable abbrev trialTorusMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)
/-- Trial integer-periodicity predicate on Euclidean space, not a committed Sobolev interface. -/
def trialIsPeriodic {d : ℕ} {E : Type*} (f : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ (k : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (k i : ℝ))) = f x
/-- The product reflection instance needs an explicit proof at the current Mathlib pin. -/
local instance trialTorusNegInvariant (d : ℕ) : (trialTorusMeasure d).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin d => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle)
    (fun _ => Measure.measurePreserving_neg AddCircle.haarAddCircle)).map_eq

/-- Translation preserves the extended norm for every exponent, including infinity. -/
theorem trialTranslateNorm {d : ℕ} {p : ℝ≥0∞} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (trialTorusMeasure d)) (a : UnitAddTorus (Fin d)) :
    eLpNorm (fun x => f (x + a)) p (trialTorusMeasure d) =
      eLpNorm f p (trialTorusMeasure d) :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_add_right _ a)

/-- Compactly supported smooth convolution preserves periodicity and is genuinely defined.
Local integrability is explicit; no global finite-exponent Lp assumption is imposed. -/
theorem trialSmoothPeriodic {d : ℕ} {κ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ : HasCompactSupport κ) (hκs : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hf : LocallyIntegrable f volume) (hfp : trialIsPeriodic f) :
    ConvolutionExists κ f (ContinuousLinearMap.lsmul ℝ ℝ) volume ∧
      ContDiff ℝ (⊤ : ℕ∞) (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) ∧
      trialIsPeriodic (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
  refine ⟨hκ.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hκs.continuous hf,
    hκ.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hκs hf, ?_⟩
  intro k x
  simp only [convolution_def]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  dsimp only
  rw [show x + WithLp.toLp 2 (fun i => (k i : ℝ)) - y =
      (x - y) + WithLp.toLp 2 (fun i => (k i : ℝ)) by abel, hfp k]

/-- A basic obstruction to using global Euclidean Lp for periodic functions (positive dimension). -/
theorem trialConstantNotGlobal {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞}
    (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    ¬ MemLp (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) p volume := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [memLp_const_iff hp hp']
  simp
/-- The proved group Young inequality applies directly to the normalized torus. -/
theorem trialTorusYoung {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)
    {f : UnitAddTorus (Fin d) → ℝ} {g : UnitAddTorus (Fin d) → F}
    (hf : MemLp f p (trialTorusMeasure d)) (hg : MemLp g q (trialTorusMeasure d)) :
    (∀ᵐ x ∂trialTorusMeasure d,
      ConvolutionExistsAt f g x (ContinuousLinearMap.lsmul ℝ ℝ) (trialTorusMeasure d)) ∧
      MemLp (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, trialTorusMeasure d] g) r
        (trialTorusMeasure d) ∧
      eLpNorm (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, trialTorusMeasure d] g) r
        (trialTorusMeasure d) ≤
        eLpNorm f p (trialTorusMeasure d) * eLpNorm g q (trialTorusMeasure d) :=
  AnalysisBase.Lp.young_convolution hp hq hpqr hf hg

/-- Translation acts on native Lp a.e. classes, independently of representative choices. -/
noncomputable def trialTorusTranslate {d : ℕ} {p : ℝ≥0∞}
    (a : UnitAddTorus (Fin d)) :
    Lp ℝ p (trialTorusMeasure d) →+ Lp ℝ p (trialTorusMeasure d) :=
  Lp.compMeasurePreserving (fun x => x + a) (measurePreserving_add_right _ a)

/-- The native translation operator is an isometry. -/
theorem trialTorusTranslate_isometry {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : UnitAddTorus (Fin d)) : Isometry (trialTorusTranslate (p := p) a) :=
  Lp.isometry_compMeasurePreserving (measurePreserving_add_right _ a)



/-- Smoothness transports through the continuous linear coordinate equivalence. -/
theorem trial_contDiff_pi_transfer {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => f x) := by
  exact hf.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff

/-- One-dimensional periodic integration by parts, with C1 regularity. -/
theorem trial_periodic_ibp_1d {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfper : Function.Periodic f 1) (hgper : Function.Periodic g 1) :
    (∫ t in (0 : ℝ)..1, f t * deriv g t) =
      -(∫ t in (0 : ℝ)..1, deriv f t * g t) := by
  have hf01 : f 1 = f 0 := by simpa using hfper 0
  have hg01 : g 1 = g 0 := by simpa using hgper 0
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hf.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hg.differentiable (by norm_num) x).hasDerivAt)
    ((hf.continuous_deriv (by norm_num)).intervalIntegrable _ _)
    ((hg.continuous_deriv (by norm_num)).intervalIntegrable _ _), hf01, hg01]
  ring

/-- The derivative of a Euclidean function along an affine line. -/
theorem trial_hasDerivAt_line {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline

/-- Periodic boundary cancellation along any period vector in any dimension.
This is line integration by parts; full-cell integration still needs coordinate Fubini. -/
theorem trial_periodic_ibp_line {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (v x : EuclideanSpace ℝ (Fin d))
    (hfper : ∀ z, f (z + v) = f z) (hgper : ∀ z, g (z + v) = g z) :
    (∫ t in (0 : ℝ)..1, f (x + t • v) * fderiv ℝ g (x + t • v) v) =
      -(∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • v) v * g (x + t • v)) := by
  have hfline : ContDiff ℝ 1 (fun t : ℝ => f (x + t • v)) :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgline : ContDiff ℝ 1 (fun t : ℝ => g (x + t • v)) :=
    hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hp (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : ∀ z, u (z + v) = u z) :
      Function.Periodic (fun t : ℝ => u (x + t • v)) 1 := by
    intro t
    simpa only [add_smul, one_smul, ← add_assoc] using hu (x + t • v)
  have hdf (t : ℝ) := (trial_hasDerivAt_line hf x v t).deriv
  have hdg (t : ℝ) := (trial_hasDerivAt_line hg x v t).deriv
  simpa only [hdf, hdg] using trial_periodic_ibp_1d hfline hgline (hp f hfper) (hp g hgper)

/-- The derivative chain rule across the coordinate equivalence; no isometry is asserted. -/
theorem trial_fderiv_pi_transfer {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => f y) x v =
      fderiv ℝ f (WithLp.ofLp x) (WithLp.ofLp v) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  exact congrArg (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => A v)
    (((hf (e x)).hasFDerivAt.comp x e.hasFDerivAt).fderiv)


/-- Translation acts strongly continuously on finite-exponent torus Lp. -/
theorem trialTorusTranslate_continuous {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Lp ℝ p (trialTorusMeasure d)) :
    Continuous (fun a : UnitAddTorus (Fin d) =>
      Lp.compMeasurePreserving (fun x : UnitAddTorus (Fin d) => x + a)
        (measurePreserving_add_right (trialTorusMeasure d) a) u) := by
  let F : UnitAddTorus (Fin d) → C(UnitAddTorus (Fin d), UnitAddTorus (Fin d)) :=
    fun a => ⟨fun x => x + a, continuous_id.add continuous_const⟩
  have hF : Continuous F :=
    ContinuousMap.continuous_of_continuous_uncurry F (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hF
    (fun a => measurePreserving_add_right (trialTorusMeasure d) a) hp


/-- The sibling's integer-periodicity condition transports without metric assumptions. -/
theorem trial_periodic_pi_iff {d : ℕ} {F : Type*} (f : (Fin d → ℝ) → F) :
    trialIsPeriodic (fun x : EuclideanSpace ℝ (Fin d) => f (WithLp.ofLp x)) ↔
      ∀ (k : Fin d → ℤ) x, f (x + fun i => (k i : ℝ)) = f x := by
  constructor
  · intro h k x
    exact h k (WithLp.toLp 2 x)
  · intro h k x
    exact h k (WithLp.ofLp x)

noncomputable section

/-- The half-open coordinate cell matching Mathlib’s torus equivalence exactly. -/
abbrev trialCell (d : ℕ) := {x : Fin d → ℝ // ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)}
/-- Lebesgue measure on the cell subtype. -/
abbrev trialCellMeasure (d : ℕ) : Measure (trialCell d) := Measure.comap Subtype.val volume
/-- Mathlib’s measurable torus–cell equivalence, specialized to the unit cell. -/
abbrev trialCellEquiv (d : ℕ) : UnitAddTorus (Fin d) ≃ᵐ trialCell d :=
  UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)
/-- The torus–cell equivalence preserves normalized measure. -/
theorem trialCellEquiv_mp (d : ℕ) : MeasurePreserving (trialCellEquiv d) (trialTorusMeasure d)
    (trialCellMeasure d) := by
  exact UnitAddTorus.measurePreserving_equivPiIoc (0 : Fin d → ℝ)
/-- Every extended norm transports through the measurable equivalence. -/
theorem trialCellNorm (d : ℕ) {F : Type*} [NormedAddCommGroup F] (f : trialCell d → F)
    (p : ENNReal) : eLpNorm (f ∘ trialCellEquiv d) p (trialTorusMeasure d) =
    eLpNorm f p (trialCellMeasure d) := by
  rw [← (trialCellEquiv_mp d).map_eq]
  exact ((trialCellEquiv d).measurableEmbedding.eLpNorm_map_measure).symm
/-- The torus–cell equivalence transports integrals, including totalized ones. -/
theorem trialCellIntegral (d : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : trialCell d → F) : (∫ x, f (trialCellEquiv d x) ∂trialTorusMeasure d) =
    ∫ x, f x ∂trialCellMeasure d :=
  (trialCellEquiv_mp d).integral_comp' f

/-- Transfer native cell Lp a.e. classes to the torus. -/
def trialCellLpLift (d : ℕ) {F : Type*} [NormedAddCommGroup F] (p : ENNReal) :
    Lp F p (trialCellMeasure d) →+ Lp F p (trialTorusMeasure d) :=
  Lp.compMeasurePreserving (trialCellEquiv d) (trialCellEquiv_mp d)
/-- The map on actual Lp classes preserves their norm. -/
theorem trialCellLpLift_norm (d : ℕ) {F : Type*} [NormedAddCommGroup F] (p : ENNReal)
    (f : Lp F p (trialCellMeasure d)) : ‖trialCellLpLift d p f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (trialCellEquiv_mp d)

/-- The Ioc unit cell in Euclidean rather than sup-norm coordinates. -/
def trialEuclideanCell (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}
/-- The same unit cell in the sibling’s coordinate representation. -/
def trialPiCell (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}
/-- Coordinate conversion preserves restricted cell volume. -/
theorem trialToLp_cell_mp (d : ℕ) : MeasurePreserving (WithLp.toLp 2)
    (volume.restrict (trialPiCell d)) (volume.restrict (trialEuclideanCell d)) := by
  exact (PiLp.volume_preserving_toLp (Fin d)).restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (trialEuclideanCell d)
/-- Coordinate conversion preserves every cell Lp quantity. -/
theorem trialEuclideanCellNorm (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin d) → F) (p : ENNReal) :
    eLpNorm (f ∘ WithLp.toLp 2) p (volume.restrict (trialPiCell d)) =
    eLpNorm f p (volume.restrict (trialEuclideanCell d)) := by
  rw [← (trialToLp_cell_mp d).map_eq]
  exact ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding.eLpNorm_map_measure).symm

/-- The global quotient map; Euclidean volume has infinite mass in positive dimension. -/
def trialQ (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun i => (x i : UnitAddCircle)
/-- A torus integral equals its Euclidean-cell lift integral. -/
theorem trialIntegralLift (d : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    (∫ x, f x ∂trialTorusMeasure d) =
      ∫ x in trialEuclideanCell d, f (trialQ d x) := by
  have h := UnitAddTorus.integral_preimage f (0 : Fin d → ℝ)
  change (∫ x, f x ∂trialTorusMeasure d) = _ at h
  rw [h]
  simp only [Pi.zero_apply, zero_add]
  change (∫ x in trialPiCell d, f (trialQ d (WithLp.toLp 2 x))) = _
  exact (trialToLp_cell_mp d).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (fun x => f (trialQ d x))
/-- Mathlib Fourier coefficients are accessible as Euclidean-cell integrals. -/
theorem trialFourierLift (d : ℕ) (f : UnitAddTorus (Fin d) → ℂ) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f n =
      ∫ x in trialEuclideanCell d, UnitAddTorus.mFourier (-n) (trialQ d x) * f (trialQ d x) := by
  exact trialIntegralLift d (fun x => UnitAddTorus.mFourier (-n) x * f x)

/-- The cell subtype has normalized mass one, also in dimension zero. -/
theorem trialCellMass (d : ℕ) : trialCellMeasure d Set.univ = 1 := by
  rw [← (trialCellEquiv_mp d).map_eq]
  simp [trialTorusMeasure]

/-- The measurable bridge identifies exactly the same a.e. equivalence classes. -/
theorem trialCellAE (d : ℕ) {F : Type*} (f g : trialCell d → F) :
    (f ∘ trialCellEquiv d) =ᵐ[trialTorusMeasure d] (g ∘ trialCellEquiv d) ↔
      f =ᵐ[trialCellMeasure d] g := by
  rw [← (trialCellEquiv_mp d).map_eq, ← (trialCellEquiv d).map_ae]
  rfl

/-- Extend any cell function periodically via the quotient and chosen cell section. -/
def trialPeriodize (d : ℕ) {F : Type*} (f : trialCell d → F)
    (x : EuclideanSpace ℝ (Fin d)) : F := f (trialCellEquiv d (trialQ d x))
/-- The periodic extension agrees pointwise with the cell function. -/
theorem trialPeriodize_cell (d : ℕ) {F : Type*} (f : trialCell d → F) (x : trialCell d) :
    trialPeriodize d f (WithLp.toLp 2 x.val) = f x := by
  exact congrArg f ((trialCellEquiv d).apply_symm_apply x)
/-- Integer-lattice shifts disappear under the quotient map. -/
theorem trialQ_integer (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    trialQ d (x + WithLp.toLp 2 (fun i => (k i : ℝ))) = trialQ d x := by
  funext i
  change ((x i + (k i : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add]
  have hk : ((k i : ℝ) : UnitAddCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨k i, by simp⟩
  rw [hk, add_zero]
/-- The cell extension is genuinely periodic, without a smoothness claim. -/
theorem trialPeriodize_periodic (d : ℕ) {F : Type*} (f : trialCell d → F)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    trialPeriodize d f (x + WithLp.toLp 2 (fun i => (k i : ℝ))) = trialPeriodize d f x := by
  simp only [trialPeriodize, trialQ_integer]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The quotient restricted to a fundamental cell preserves all extended Lp quantities. -/
theorem trialQuotient_eLpNorm (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    (f : UnitAddTorus (Fin d) → F) (p : ENNReal) :
    eLpNorm (f ∘ trialQ d) p (volume.restrict (trialEuclideanCell d)) =
      eLpNorm f p (trialTorusMeasure d) := by
  have hs : MeasurableSet {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)} :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hsub := (MeasurableEmbedding.subtype_coe hs).eLpNorm_map_measure
    (μ := trialCellMeasure d) (p := p)
    (g := fun x : Fin d → ℝ => f (fun i => (x i : UnitAddCircle)))
  dsimp only [trialCellMeasure] at hsub
  erw [map_comap_subtype_coe hs] at hsub
  have hnorm : eLpNorm (f ∘ (trialCellEquiv d).symm) p (trialCellMeasure d) =
      eLpNorm f p (trialTorusMeasure d) := by
    rw [← (trialCellEquiv_mp d).symm.map_eq]
    exact ((trialCellEquiv d).symm.measurableEmbedding.eLpNorm_map_measure).symm
  calc
    eLpNorm (f ∘ trialQ d) p (volume.restrict (trialEuclideanCell d)) =
      eLpNorm ((f ∘ trialQ d) ∘ WithLp.toLp 2) p (volume.restrict (trialPiCell d)) :=
      (trialEuclideanCellNorm d (f ∘ trialQ d) p).symm
    _ = eLpNorm (f ∘ (trialCellEquiv d).symm) p (trialCellMeasure d) := by
      change eLpNorm (fun x : Fin d → ℝ => f (fun i => (x i : UnitAddCircle))) p
        (volume.restrict (trialPiCell d)) =
        eLpNorm (fun x : trialCell d => f (fun i => (x.val i : UnitAddCircle))) p
          (trialCellMeasure d)
      simpa only [trialPiCell, zero_add, Function.comp_def] using hsub
    _ = eLpNorm f p (trialTorusMeasure d) := hnorm

/-- Changing the half-open seam convention does not change restricted volume. -/
theorem trialCellIco_eq_Ioc (d : ℕ) :
    volume.restrict {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ico (0 : ℝ) 1} =
      volume.restrict (trialEuclideanCell d) := by
  apply Measure.restrict_congr_set
  have h : {x : Fin d → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} =ᵐ[volume]
      {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    simpa only [Set.pi, Set.mem_univ, forall_const, volume_pi] using
      (Measure.ae_eq_set_pi (I := Set.univ) (μ := fun _ : Fin d => (volume : Measure ℝ))
        (s := fun _ => Ico (0 : ℝ) 1) (t := fun _ => Ioc (0 : ℝ) 1)
        (fun _ _ => Ico_ae_eq_Ioc))
  exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae h

/-- Euclidean translations of a group lift agree with the native group translations. -/
theorem trial_lift_translate {d : ℕ} {F : Type*} (f : UnitAddTorus (Fin d) → F)
    (x a : EuclideanSpace ℝ (Fin d)) :
    f (trialQ d (x + a)) = f (trialQ d x + trialQ d a) := rfl

/-- Young's actual group bound transfers directly to periodic Euclidean cell norms. -/
theorem trial_lifted_young_bound {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)
    {f : UnitAddTorus (Fin d) → ℝ} {g : UnitAddTorus (Fin d) → F}
    (hf : MemLp f p (trialTorusMeasure d)) (hg : MemLp g q (trialTorusMeasure d)) :
    eLpNorm ((f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, trialTorusMeasure d] g) ∘ trialQ d) r
        (volume.restrict (trialEuclideanCell d)) ≤
      eLpNorm (f ∘ trialQ d) p (volume.restrict (trialEuclideanCell d)) *
        eLpNorm (g ∘ trialQ d) q (volume.restrict (trialEuclideanCell d)) := by
  rw [trialQuotient_eLpNorm, trialQuotient_eLpNorm, trialQuotient_eLpNorm]
  exact (trialTorusYoung hp hq hpqr hf hg).2.2

end

end AnalysisBase.Domains
