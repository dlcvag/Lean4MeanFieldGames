/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Torus measure and Euclidean calculus bridge

Compiled evidence comparing periodic Euclidean representatives with `UnitAddTorus`.
The semantic definitions are imported from `Spec/Domains/Torus`; this module proves their
measure and calculus bridges.
The coordinate-space sibling supplied the periodicity/IBP design; proofs use current Mathlib.
The coordinate-Fubini proof below is adapted from StationaryMFG/Periodic/WeakDerivative.lean,
Copyright (c) 2026 Diogo Gomes, Apache 2.0; modified for Euclidean coordinates.
See `docs/TORUS_MODEL.md` for scope, provenance and remaining interfaces.

Source: `StationaryMFG/Periodic/WeakDerivative.lean` (Diogo Gomes, Apache 2.0). This file is
modified from it (modified for Euclidean coordinates). Source commit: `StationaryMFG` commit
`d416e0a` (2026-05-28). See `NOTICE.md`.
-/

open MeasureTheory Set
open scoped ENNReal Convolution ContDiff

namespace AnalysisBase.Domains

/-- The product reflection instance needs an explicit proof at the current Mathlib pin. -/
local instance torusNegInvariant (d : ℕ) : (torusMeasure d).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin d => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle)
    (fun _ => Measure.measurePreserving_neg AddCircle.haarAddCircle)).map_eq

/-- Translation preserves the extended norm for every exponent, including infinity. -/
theorem translate_eLpNorm {d : ℕ} {p : ℝ≥0∞} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (torusMeasure d)) (a : UnitAddTorus (Fin d)) :
    eLpNorm (fun x => f (x + a)) p (torusMeasure d) =
      eLpNorm f p (torusMeasure d) :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_add_right _ a)

/-- Translation acts on native Lp a.e. classes, independently of representative choices. -/
noncomputable def torusTranslate {d : ℕ} {p : ℝ≥0∞}
    (a : UnitAddTorus (Fin d)) :
    Lp ℝ p (torusMeasure d) →+ Lp ℝ p (torusMeasure d) :=
  Lp.compMeasurePreserving (fun x => x + a) (measurePreserving_add_right _ a)

/-- The native translation operator is an isometry. -/
theorem torusTranslate_isometry {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : UnitAddTorus (Fin d)) : Isometry (torusTranslate (p := p) a) :=
  Lp.isometry_compMeasurePreserving (measurePreserving_add_right _ a)



/-- Smoothness transports through the continuous linear coordinate equivalence. -/
theorem contDiff_pi_transfer {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => f x) := by
  exact hf.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff

/-- One-dimensional periodic integration by parts, with C1 regularity. -/
theorem periodic_ibp_1d {f g : ℝ → ℝ}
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
theorem hasDerivAt_line {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline

/-- Periodic boundary cancellation along any period vector in any dimension.
This is line integration by parts; full-cell integration still needs coordinate Fubini. -/
theorem periodic_ibp_line {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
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
  have hdf (t : ℝ) := (hasDerivAt_line hf x v t).deriv
  have hdg (t : ℝ) := (hasDerivAt_line hg x v t).deriv
  simpa only [hdf, hdg] using periodic_ibp_1d hfline hgline (hp f hfper) (hp g hgper)

/-- The derivative chain rule across the coordinate equivalence; no isometry is asserted. -/
theorem fderiv_pi_transfer {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => f y) x v =
      fderiv ℝ f (WithLp.ofLp x) (WithLp.ofLp v) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  exact congrArg (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => A v)
    (((hf (e x)).hasFDerivAt.comp x e.hasFDerivAt).fderiv)


/-- Translation acts strongly continuously on finite-exponent torus Lp. -/
theorem torusTranslate_continuous {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Lp ℝ p (torusMeasure d)) :
    Continuous (fun a : UnitAddTorus (Fin d) =>
      Lp.compMeasurePreserving (fun x : UnitAddTorus (Fin d) => x + a)
        (measurePreserving_add_right (torusMeasure d) a) u) := by
  let F : UnitAddTorus (Fin d) → C(UnitAddTorus (Fin d), UnitAddTorus (Fin d)) :=
    fun a => ⟨fun x => x + a, continuous_id.add continuous_const⟩
  have hF : Continuous F :=
    ContinuousMap.continuous_of_continuous_uncurry F (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hF
    (fun a => measurePreserving_add_right (torusMeasure d) a) hp


/-- The sibling's integer-periodicity condition transports without metric assumptions. -/
theorem periodic_pi_iff {d : ℕ} {F : Type*} (f : (Fin d → ℝ) → F) :
    IsPeriodic (fun x : EuclideanSpace ℝ (Fin d) => f (WithLp.ofLp x)) ↔
      ∀ (k : Fin d → ℤ) x, f (x + fun i => (k i : ℝ)) = f x := by
  constructor
  · intro h k x
    exact h k (WithLp.toLp 2 x)
  · intro h k x
    exact h k (WithLp.ofLp x)

noncomputable section

/-- Lebesgue measure on the cell subtype. -/
abbrev cellMeasure (d : ℕ) : Measure (Cell d) := Measure.comap Subtype.val volume
/-- The torus–cell equivalence preserves normalized measure. -/
theorem cellEquiv_measurePreserving (d : ℕ) : MeasurePreserving (cellEquiv d) (torusMeasure d)
    (cellMeasure d) := by
  exact UnitAddTorus.measurePreserving_equivPiIoc (0 : Fin d → ℝ)
/-- Every extended norm transports through the measurable equivalence. -/
theorem cell_eLpNorm (d : ℕ) {F : Type*} [NormedAddCommGroup F] (f : Cell d → F)
    (p : ENNReal) : eLpNorm (f ∘ cellEquiv d) p (torusMeasure d) =
    eLpNorm f p (cellMeasure d) := by
  rw [← (cellEquiv_measurePreserving d).map_eq]
  exact ((cellEquiv d).measurableEmbedding.eLpNorm_map_measure).symm
/-- The torus–cell equivalence transports integrals, including totalized ones. -/
theorem cell_integral (d : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Cell d → F) : (∫ x, f (cellEquiv d x) ∂torusMeasure d) =
    ∫ x, f x ∂cellMeasure d :=
  (cellEquiv_measurePreserving d).integral_comp' f

/-- Transfer native cell Lp a.e. classes to the torus. -/
def cellLpLift (d : ℕ) {F : Type*} [NormedAddCommGroup F] (p : ENNReal) :
    Lp F p (cellMeasure d) →+ Lp F p (torusMeasure d) :=
  Lp.compMeasurePreserving (cellEquiv d) (cellEquiv_measurePreserving d)
/-- The map on actual Lp classes preserves their norm. -/
theorem cellLpLift_norm (d : ℕ) {F : Type*} [NormedAddCommGroup F] (p : ENNReal)
    (f : Lp F p (cellMeasure d)) : ‖cellLpLift d p f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (cellEquiv_measurePreserving d)

/-- The same unit cell in the sibling’s coordinate representation. -/
def piCell (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}
/-- Coordinate conversion preserves restricted cell volume. -/
theorem toLp_cell_measurePreserving (d : ℕ) : MeasurePreserving (WithLp.toLp 2)
    (volume.restrict (piCell d)) (volume.restrict (euclideanCell d)) := by
  exact (PiLp.volume_preserving_toLp (Fin d)).restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (euclideanCell d)
/-- Coordinate conversion preserves every cell Lp quantity. -/
theorem euclideanCell_eLpNorm (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin d) → F) (p : ENNReal) :
    eLpNorm (f ∘ WithLp.toLp 2) p (volume.restrict (piCell d)) =
    eLpNorm f p (volume.restrict (euclideanCell d)) := by
  rw [← (toLp_cell_measurePreserving d).map_eq]
  exact ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding.eLpNorm_map_measure).symm

/-- A torus integral equals its Euclidean-cell lift integral. -/
theorem integral_lift (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (f : UnitAddTorus (Fin d) → F) :
    (∫ x, f x ∂torusMeasure d) =
      ∫ x in euclideanCell d, f (torusQuotient d x) := by
  have h := UnitAddTorus.integral_preimage f (0 : Fin d → ℝ)
  change (∫ x, f x ∂torusMeasure d) = _ at h
  rw [h]
  simp only [Pi.zero_apply, zero_add]
  change (∫ x in piCell d, f (torusQuotient d (WithLp.toLp 2 x))) = _
  exact (toLp_cell_measurePreserving d).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (fun x => f (torusQuotient d x))
/-- Mathlib Fourier coefficients are accessible as Euclidean-cell integrals. -/
theorem fourier_lift (d : ℕ) (f : UnitAddTorus (Fin d) → ℂ) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f n =
      ∫ x in euclideanCell d,
        UnitAddTorus.mFourier (-n) (torusQuotient d x) * f (torusQuotient d x) := by
  exact integral_lift d (fun x => UnitAddTorus.mFourier (-n) x * f x)

/-- The cell subtype has normalized mass one, also in dimension zero. -/
theorem cellMeasure_univ (d : ℕ) : cellMeasure d Set.univ = 1 := by
  rw [← (cellEquiv_measurePreserving d).map_eq]
  simp [torusMeasure]

/-- The measurable bridge identifies exactly the same a.e. equivalence classes. -/
theorem cell_ae_eq_iff (d : ℕ) {F : Type*} (f g : Cell d → F) :
    (f ∘ cellEquiv d) =ᵐ[torusMeasure d] (g ∘ cellEquiv d) ↔
      f =ᵐ[cellMeasure d] g := by
  rw [← (cellEquiv_measurePreserving d).map_eq, ← (cellEquiv d).map_ae]
  rfl

/-- Extend any cell function periodically via the quotient and chosen cell section. -/
def periodize (d : ℕ) {F : Type*} (f : Cell d → F)
    (x : EuclideanSpace ℝ (Fin d)) : F := f (cellEquiv d (torusQuotient d x))
/-- The periodic extension agrees pointwise with the cell function. -/
theorem periodize_cell (d : ℕ) {F : Type*} (f : Cell d → F) (x : Cell d) :
    periodize d f (WithLp.toLp 2 x.val) = f x := by
  exact congrArg f ((cellEquiv d).apply_symm_apply x)
/-- Integer-lattice shifts disappear under the quotient map. -/
theorem torusQuotient_integer (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    torusQuotient d (x + WithLp.toLp 2 (fun i => (k i : ℝ))) = torusQuotient d x := by
  funext i
  change ((x i + (k i : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add]
  have hk : ((k i : ℝ) : UnitAddCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨k i, by simp⟩
  rw [hk, add_zero]
/-- The cell extension is genuinely periodic, without a smoothness claim. -/
theorem periodize_periodic (d : ℕ) {F : Type*} (f : Cell d → F)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    periodize d f (x + WithLp.toLp 2 (fun i => (k i : ℝ))) = periodize d f x := by
  simp only [periodize, torusQuotient_integer]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The quotient restricted to a fundamental cell preserves all extended Lp quantities. -/
theorem quotient_eLpNorm (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    (f : UnitAddTorus (Fin d) → F) (p : ENNReal) :
    eLpNorm (f ∘ torusQuotient d) p (volume.restrict (euclideanCell d)) =
      eLpNorm f p (torusMeasure d) := by
  have hs : MeasurableSet {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)} :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hsub := (MeasurableEmbedding.subtype_coe hs).eLpNorm_map_measure
    (μ := cellMeasure d) (p := p)
    (g := fun x : Fin d → ℝ => f (fun i => (x i : UnitAddCircle)))
  dsimp only [cellMeasure] at hsub
  erw [map_comap_subtype_coe hs] at hsub
  have hnorm : eLpNorm (f ∘ (cellEquiv d).symm) p (cellMeasure d) =
      eLpNorm f p (torusMeasure d) := by
    rw [← (cellEquiv_measurePreserving d).symm.map_eq]
    exact ((cellEquiv d).symm.measurableEmbedding.eLpNorm_map_measure).symm
  calc
    eLpNorm (f ∘ torusQuotient d) p (volume.restrict (euclideanCell d)) =
      eLpNorm ((f ∘ torusQuotient d) ∘ WithLp.toLp 2) p (volume.restrict (piCell d)) :=
      (euclideanCell_eLpNorm d (f ∘ torusQuotient d) p).symm
    _ = eLpNorm (f ∘ (cellEquiv d).symm) p (cellMeasure d) := by
      change eLpNorm (fun x : Fin d → ℝ => f (fun i => (x i : UnitAddCircle))) p
        (volume.restrict (piCell d)) =
        eLpNorm (fun x : Cell d => f (fun i => (x.val i : UnitAddCircle))) p
          (cellMeasure d)
      simpa only [piCell, zero_add, Function.comp_def] using hsub
    _ = eLpNorm f p (torusMeasure d) := hnorm

/-- Changing the half-open seam convention does not change restricted volume. -/
theorem cellIco_eq_Ioc (d : ℕ) :
    volume.restrict {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ico (0 : ℝ) 1} =
      volume.restrict (euclideanCell d) := by
  apply Measure.restrict_congr_set
  have h : {x : Fin d → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} =ᵐ[volume]
      {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    simpa only [Set.pi, Set.mem_univ, forall_const, volume_pi] using
      (Measure.ae_eq_set_pi (I := Set.univ) (μ := fun _ : Fin d => (volume : Measure ℝ))
        (s := fun _ => Ico (0 : ℝ) 1) (t := fun _ => Ioc (0 : ℝ) 1)
        (fun _ _ => Ico_ae_eq_Ioc))
  exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae h

/-- Euclidean translations of a group lift agree with the native group translations. -/
theorem lift_translate {d : ℕ} {F : Type*} (f : UnitAddTorus (Fin d) → F)
    (x a : EuclideanSpace ℝ (Fin d)) :
    f (torusQuotient d (x + a)) = f (torusQuotient d x + torusQuotient d a) := rfl

/-- The quotient is measure preserving when its source is one fundamental cell. -/
theorem torusQuotient_measurePreserving (d : ℕ) :
    MeasurePreserving (torusQuotient d) (volume.restrict (euclideanCell d))
      (torusMeasure d) := by
  have hpi : MeasurePreserving (fun x : Fin d → ℝ => (fun i => (x i : UnitAddCircle)))
      (volume.restrict (piCell d)) (torusMeasure d) := by
    have hhaar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    convert measurePreserving_pi (fun _ : Fin d => volume.restrict (Ioc (0 : ℝ) 1))
      (fun _ => AddCircle.haarAddCircle)
      (fun _ => by simpa only [hhaar, zero_add] using
        AddCircle.measurePreserving_mk 1 (0 : ℝ)) using 1
    · rw [volume_pi, ← Measure.restrict_pi_pi]
      simp only [piCell, Set.pi, Set.mem_univ, forall_const]
  have hof : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
      (volume.restrict (euclideanCell d)) (volume.restrict (piCell d)) :=
    (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding (piCell d)
  exact hpi.comp hof

/-- Coordinate Fubini and periodic endpoint cancellation make the integral of a derivative zero. -/
theorem integral_pi_partialDeriv_eq_zero {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (hF_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) F)
    (hF_per : ∀ (k : Fin d → ℤ) x, F (x + fun j => (k j : ℝ)) = F x) (i : Fin d) :
    (∫ x in piCell d, fderiv ℝ F x (Pi.single i 1)) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Fin.size_positive i).ne' with ⟨n, rfl⟩
  set e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i with he_def
  have hem : MeasurePreserving e (volume) ((volume).prod (volume)) := by
    have := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    convert this using 1
  have he_symm_eq : ∀ p : ℝ × (Fin n → ℝ),
      e.symm p = i.insertNth p.1 p.2 := by
    intro p
    rfl
  have hpre :
      e.symm ⁻¹' piCell (n + 1) =
        Ioc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1) := by
    ext ⟨t, y⟩
    simp only [mem_preimage, piCell, mem_ofPred_eq, mem_prod, mem_Ioc, mem_pi,
      mem_univ, true_imp_iff]
    rw [he_symm_eq]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h1 := h i
        rw [Fin.insertNth_apply_same] at h1
        exact h1
      · intro j
        have hj := h (i.succAbove j)
        rw [Fin.insertNth_apply_succAbove] at hj
        exact hj
    · rintro ⟨ht, hy⟩
      intro j
      rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k, rfl⟩
      · subst hj
        rw [Fin.insertNth_apply_same]
        exact ht
      · rw [Fin.insertNth_apply_succAbove]
        exact hy k
  have hCont_full : Continuous fun x : Fin (n + 1) → ℝ =>
      fderiv ℝ F x (Pi.single i 1) :=
    (hF_smooth.continuous_fderiv (by decide : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0)).clm_apply
      continuous_const
  have he_symm_cont : Continuous (e.symm : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
    change Continuous
      (fun p : ℝ × (Fin n → ℝ) => i.insertNth (α := fun _ => ℝ) p.1 p.2)
    exact Continuous.finInsertNth (A := fun _ => ℝ) i continuous_fst continuous_snd
  have hCont : Continuous fun p : ℝ × (Fin n → ℝ) =>
      fderiv ℝ F (e.symm p) (Pi.single i 1) :=
    hCont_full.comp he_symm_cont
  have hsymm_meas : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) volume :=
    hem.symm
  have hcube_image : (piCell (n + 1) : Set (Fin (n + 1) → ℝ)) =
      e.symm '' (e.symm ⁻¹' piCell (n + 1)) :=
    (Set.image_preimage_eq _ e.symm.surjective).symm
  rw [hcube_image,
      hsymm_meas.setIntegral_image_emb e.symm.measurableEmbedding
        (fun x => fderiv ℝ F x (Pi.single i 1)) _,
      hpre]
  have hcompact :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) fun _ => Icc (0 : ℝ) 1) := by
    refine isCompact_Icc.prod ?_
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub :
      Ioc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1) ⊆
        Icc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) fun _ => Icc (0 : ℝ) 1 := by
    intro p hp
    refine ⟨?_, ?_⟩
    · exact Ioc_subset_Icc_self hp.1
    · intro j _
      exact Ioc_subset_Icc_self (hp.2 j (mem_univ _))
  have hLocInt :
      LocallyIntegrable (fun p : ℝ × (Fin n → ℝ) =>
        fderiv ℝ F (e.symm p) (Pi.single i 1))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
    exact hCont.locallyIntegrable
  have hIntegrableOnCompact :
      IntegrableOn (fun p : ℝ × (Fin n → ℝ) =>
        fderiv ℝ F (e.symm p) (Pi.single i 1))
        (Icc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) fun _ => Icc (0 : ℝ) 1)
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    hLocInt.integrableOn_isCompact hcompact
  have hIntegrableOn :
      IntegrableOn (fun p : ℝ × (Fin n → ℝ) =>
        fderiv ℝ F (e.symm p) (Pi.single i 1))
        (Ioc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    hIntegrableOnCompact.mono_set hsub
  have hIntOnRestrict :
      Integrable (fun p : ℝ × (Fin n → ℝ) =>
          fderiv ℝ F (e.symm p) (Pi.single i 1))
        (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
          ((volume : Measure (Fin n → ℝ)).restrict
            (pi (univ : Set (Fin n)) fun _ => Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hIntegrableOn
  have hFubini :
      ∫ p in Ioc (0 : ℝ) 1 ×ˢ pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1),
          fderiv ℝ F (e.symm p) (Pi.single i 1)
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) =
        ∫ y in pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1),
          ∫ t in Ioc (0 : ℝ) 1,
            fderiv ℝ F (i.insertNth t y) (Pi.single i 1) := by
    rw [← Measure.prod_restrict]
    rw [integral_prod_symm _ hIntOnRestrict]
    rfl
  rw [hFubini]
  have hzero :
      ∀ y : Fin n → ℝ,
        ∫ t in Ioc (0 : ℝ) 1,
            fderiv ℝ F (i.insertNth t y) (Pi.single i 1) = 0 := by
    intro y
    set Fy : ℝ → ℝ := fun t => F (i.insertNth t y) with hFy_def
    have hins_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω)
        (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) := by
      rw [contDiff_pi]
      intro j
      rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k, rfl⟩
      · subst hj
        simp_rw [Fin.insertNth_apply_same]
        exact contDiff_id
      · simp_rw [Fin.insertNth_apply_succAbove]
        exact contDiff_const
    have hFy_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) Fy := hF_smooth.comp hins_smooth
    have hFy_deriv : ∀ t : ℝ,
        HasDerivAt Fy
          (fderiv ℝ F (i.insertNth t y) (Pi.single i 1)) t := by
      intro t
      have hF_diff : HasFDerivAt F (fderiv ℝ F (i.insertNth t y))
          (i.insertNth t y) :=
        ((hF_smooth.differentiable (by decide : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0))
          (i.insertNth t y)).hasFDerivAt
      have hins_deriv :
          HasDerivAt (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y)
            (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) t := by
        rw [hasDerivAt_pi]
        intro j
        rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k, rfl⟩
        · subst hj
          simp_rw [Fin.insertNth_apply_same, Pi.single_eq_same]
          exact hasDerivAt_id _
        · simp_rw [Fin.insertNth_apply_succAbove]
          have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
          rw [Pi.single_eq_of_ne hne]
          exact hasDerivAt_const _ _
      have hcomp := hF_diff.comp_hasDerivAt t hins_deriv
      exact hcomp
    have hFy'_cont : Continuous fun t =>
        fderiv ℝ F (i.insertNth t y) (Pi.single i 1) := by
      have hcont : Continuous (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) :=
        Continuous.finInsertNth (A := fun _ => ℝ) i continuous_id continuous_const
      exact hCont_full.comp hcont
    have hFy'_int :
        IntervalIntegrable
          (fun t => fderiv ℝ F (i.insertNth t y) (Pi.single i 1))
          volume 0 1 := hFy'_cont.intervalIntegrable _ _
    have hFTC :
        ∫ t in (0 : ℝ)..1,
            fderiv ℝ F (i.insertNth t y) (Pi.single i 1) =
          Fy 1 - Fy 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hFy_deriv t) hFy'_int
    rw [show (∫ t in Ioc (0 : ℝ) 1,
              fderiv ℝ F (i.insertNth t y) (Pi.single i 1)) =
            ∫ t in (0 : ℝ)..1,
              fderiv ℝ F (i.insertNth t y) (Pi.single i 1) from ?_]
    · rw [hFTC]
      have hperFy : Fy 1 = Fy 0 := by
        have hper_apply :
            F (i.insertNth (0 : ℝ) y +
                fun j => (((Pi.single (M := fun _ => ℤ) i (1 : ℤ)) j : ℤ) : ℝ)) =
              F (i.insertNth (0 : ℝ) y) :=
          hF_per (Pi.single (M := fun _ => ℤ) i (1 : ℤ)) _
        change F (i.insertNth (1 : ℝ) y) = F (i.insertNth (0 : ℝ) y)
        convert hper_apply using 2
        ext j
        rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k, rfl⟩
        · subst hj
          simp
        · simp [Fin.succAbove_ne]
      rw [hperFy]; ring
    · rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simp_rw [hzero]
  simp

/-- A continuous Euclidean function is integrable on the fundamental cell. -/
theorem integrableOn_euclideanCell {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) : IntegrableOn f (euclideanCell d) := by
  apply ((toLp_cell_measurePreserving d).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp
  have hc : Continuous (f ∘ WithLp.toLp 2) :=
    hf.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
  exact (hc.locallyIntegrable.integrableOn_isCompact
    (isCompact_univ_pi (fun _ : Fin d => isCompact_Icc))).mono_set
    (fun x hx j _ => Ioc_subset_Icc_self (hx j))

/-- A smooth periodic Euclidean derivative has zero integral over the full cell. -/
theorem integral_partialDeriv_eq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfp : IsPeriodic f) (i : Fin d) :
    (∫ x in euclideanCell d, partialDeriv i f x) = 0 := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have hdiff (x : Fin d → ℝ) :
      fderiv ℝ (f ∘ e) x (Pi.single i 1) = partialDeriv i f (e x) := by
    exact congrArg (fun A : (Fin d → ℝ) →L[ℝ] ℝ => A (Pi.single i 1))
      (((hf.differentiable (by decide) (e x)).hasFDerivAt.comp x e.hasFDerivAt).fderiv)
  rw [← (toLp_cell_measurePreserving d).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (partialDeriv i f)]
  change (∫ x in piCell d, partialDeriv i f (e x)) = 0
  simp_rw [← hdiff]
  apply integral_pi_partialDeriv_eq_zero _ (hf.comp e.contDiff)
  intro k x
  exact hfp k (e x)

/-- Full-cell integration by parts for smooth periodic Euclidean functions.
The proof uses coordinate Fubini, the fundamental theorem of calculus and the product rule. -/
theorem periodic_cell_integration_by_parts {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfp : IsPeriodic f) (hgp : IsPeriodic g) (i : Fin d) :
    (∫ x in euclideanCell d, partialDeriv i f x * g x) =
      -(∫ x in euclideanCell d, f x * partialDeriv i g x) := by
  have hprod : IsPeriodic (fun x => f x * g x) := by
    intro k x
    dsimp only
    rw [hfp k x, hgp k x]
  have hz := integral_partialDeriv_eq_zero (hf.mul hg) hprod i
  have hmul (x : EuclideanSpace ℝ (Fin d)) :
      partialDeriv i (fun y => f y * g y) x =
        partialDeriv i f x * g x + f x * partialDeriv i g x := by
    unfold partialDeriv
    rw [fderiv_fun_mul (hf.differentiable (by decide) x)
      (hg.differentiable (by decide) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hmul] at hz
  have hdf : Continuous (partialDeriv i f) :=
    (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  have hdg : Continuous (partialDeriv i g) :=
    (hg.continuous_fderiv (by decide)).clm_apply continuous_const
  have hab : IntegrableOn (fun x => partialDeriv i f x * g x) (euclideanCell d) :=
    integrableOn_euclideanCell (hdf.mul hg.continuous)
  have hcd : IntegrableOn (fun x => f x * partialDeriv i g x) (euclideanCell d) :=
    integrableOn_euclideanCell (hf.continuous.mul hdg)
  rw [integral_add hab hcd] at hz
  linarith

/-- Lifting through the cell quotient preserves and reflects almost-everywhere equality. -/
theorem lift_ae_eq_iff {d : ℕ} {f g : UnitAddTorus (Fin d) → ℝ} :
    (f ∘ torusQuotient d) =ᵐ[volume.restrict (euclideanCell d)] (g ∘ torusQuotient d) ↔
      f =ᵐ[torusMeasure d] g := by
  calc
    _ ↔ eLpNorm ((fun x => f x - g x) ∘ torusQuotient d) 1
        (volume.restrict (euclideanCell d)) = 0 := by
      rw [eLpNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≠ 0)]
      simp only [Filter.EventuallyEq, Function.comp_def, Pi.zero_apply, sub_eq_zero]
    _ ↔ eLpNorm (fun x => f x - g x) 1 (torusMeasure d) = 0 := by
      rw [quotient_eLpNorm]
    _ ↔ _ := by
      rw [eLpNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≠ 0)]
      simp only [Filter.EventuallyEq, Pi.zero_apply, sub_eq_zero]

/-- A lattice-periodic function takes the same value on every quotient fibre. -/
theorem IsPeriodic.eq_of_quotient_eq {d : ℕ} {E : Type*}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsPeriodic f)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : torusQuotient d x = torusQuotient d y) :
    f x = f y := by
  have hk : ∀ i : Fin d, ∃ k : ℤ, (k : ℝ) = x i - y i := by
    intro i
    have hi : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun hxy i
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
  choose k hk using hk
  have h : x = y + WithLp.toLp 2 (fun i => (k i : ℝ)) := by
    ext i
    change x i = y i + (k i : ℝ)
    linarith [hk i]
  rw [h, hf k y]

/-- Restricting a periodic function to the cell and periodizing recovers it everywhere. -/
theorem IsPeriodic.periodize_restrict {d : ℕ} {E : Type*}
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IsPeriodic f)
    (x : EuclideanSpace ℝ (Fin d)) :
    periodize d (fun y : Cell d => f (WithLp.toLp 2 y.val)) x = f x := by
  apply hf.eq_of_quotient_eq
  exact (cellEquiv d).symm_apply_apply (torusQuotient d x)

/-- Integer-periodicity is inherited by the classical coordinate derivative. -/
theorem IsPeriodic.partialDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPeriodic f) (i : Fin d) : IsPeriodic (partialDeriv i f) := by
  intro k x
  have h : (fun y => f (y + WithLp.toLp 2 (fun j => (k j : ℝ)))) = f := funext (hf k)
  unfold AnalysisBase.Domains.partialDeriv
  rw [← fderiv_comp_add_right, h]

end

end AnalysisBase.Domains
