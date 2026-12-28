/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Spec.Domains.CubeTorus

/-!
# Half-open cube and torus functions

Functions on supremum-norm coordinates transfer to the torus through its existing section.
The section takes values in `(0,1]^d`; restricted Lebesgue measure agrees with that on
`[0,1)^d`. Thus all measure-theoretic transfers below apply without periodicity, even
to functions that are not measurable. Smooth tests additionally preserve their classical
coordinate derivatives under the continuous linear change of norm.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace AnalysisBase.Domains

noncomputable section

private theorem cube_restrict_eq_piCell (d : ℕ) :
    volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1) =
      volume.restrict (piCell d) := by
  apply Measure.restrict_congr_set
  simpa only [piCell, Set.pi, Set.mem_univ, forall_const, volume_pi] using
    (Measure.ae_eq_set_pi (I := Set.univ) (μ := fun _ : Fin d => (volume : Measure ℝ))
      (s := fun _ => Ico (0 : ℝ) 1) (t := fun _ => Ioc (0 : ℝ) 1)
      (fun _ _ => Ico_ae_eq_Ioc))

private theorem cubeSection_measurableEmbedding (d : ℕ) :
    MeasurableEmbedding (fun x => WithLp.ofLp (torusSection d x)) := by
  exact (MeasurableEmbedding.subtype_coe
    (MeasurableSet.univ_pi' fun _ : Fin d => measurableSet_Ioc)).comp
    (cellEquiv d).measurableEmbedding

private theorem cubeSection_measurePreserving (d : ℕ) :
    MeasurePreserving (fun x => WithLp.ofLp (torusSection d x)) (torusMeasure d)
      (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
  rw [cube_restrict_eq_piCell]
  refine ⟨(cubeSection_measurableEmbedding d).measurable, ?_⟩
  change Measure.map (Subtype.val ∘ cellEquiv d) _ = _
  rw [← Measure.map_map measurable_subtype_coe (cellEquiv d).measurable,
    (cellEquiv_measurePreserving d).map_eq]
  dsimp only [cellMeasure]
  erw [map_comap_subtype_coe (MeasurableSet.univ_pi' fun _ : Fin d => measurableSet_Ioc)]
  simp only [piCell, zero_add]

/-- Every extended Lp norm is preserved, including the exponents zero and infinity. -/
theorem cubeToTorus_eLpNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    eLpNorm (cubeToTorus f) p (torusMeasure d) =
      eLpNorm f p (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
  rw [← (cubeSection_measurePreserving d).map_eq]
  exact (cubeSection_measurableEmbedding d).eLpNorm_map_measure.symm

/-- Almost-everywhere strong measurability transfers in both directions. -/
theorem cubeToTorus_aestronglyMeasurable_iff {d : ℕ} {E : Type*} [TopologicalSpace E]
    (f : (Fin d → ℝ) → E) :
    AEStronglyMeasurable (cubeToTorus f) (torusMeasure d) ↔
      AEStronglyMeasurable f
        (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
  rw [← (cubeSection_measurePreserving d).map_eq]
  exact (cubeSection_measurableEmbedding d).aestronglyMeasurable_map_iff.symm

/-- Membership in Lp is equivalent on the half-open cube and the torus, for every exponent. -/
theorem cubeToTorus_memLp_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    MemLp (cubeToTorus f) p (torusMeasure d) ↔
      MemLp f p (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
  rw [← (cubeSection_measurePreserving d).map_eq]
  exact (cubeSection_measurableEmbedding d).memLp_map_measure_iff.symm

/-- Integrability transfers in both directions without any periodicity assumption. -/
theorem cubeToTorus_integrable_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin d → ℝ) → E) :
    Integrable (cubeToTorus f) (torusMeasure d) ↔
      Integrable f
        (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
  exact (cubeSection_measurePreserving d).integrable_comp_emb
    (cubeSection_measurableEmbedding d)

/-- Bochner integrals agree, including Mathlib's totalized nonintegrable cases. -/
theorem cubeToTorus_integral {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin d → ℝ) → E) :
    (∫ x, cubeToTorus f x ∂torusMeasure d) =
      ∫ x, f x ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
  exact (cubeSection_measurePreserving d).integral_comp
    (cubeSection_measurableEmbedding d) f

/-- Arbitrary almost-everywhere predicates on function values transfer in both directions. -/
theorem cubeToTorus_ae_iff {d : ℕ} {E : Type*} (f : (Fin d → ℝ) → E) (P : E → Prop) :
    (∀ᵐ x ∂torusMeasure d, P (cubeToTorus f x)) ↔
      ∀ᵐ x ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1), P (f x) := by
  rw [← (cubeSection_measurePreserving d).map_eq]
  exact ((cubeSection_measurableEmbedding d).ae_map_iff
    (p := fun x => P (f x))).symm

/-- The transfer identifies exactly the same almost-everywhere equivalence classes. -/
theorem cubeToTorus_ae_eq_iff {d : ℕ} {E : Type*} (f g : (Fin d → ℝ) → E) :
    cubeToTorus f =ᵐ[torusMeasure d] cubeToTorus g ↔
      f =ᵐ[volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)] g := by
  exact cubeToTorus_ae_iff (fun x => (f x, g x)) (fun y => y.1 = y.2)

/-- The transfer commutes with arbitrary pointwise composition. -/
theorem cubeToTorus_comp {d : ℕ} {E G : Type*} (F : E → G) (f : (Fin d → ℝ) → E) :
    cubeToTorus (F ∘ f) = F ∘ cubeToTorus f := rfl

/-- The transfer commutes with pointwise multiplication. -/
theorem cubeToTorus_mul {d : ℕ} {E : Type*} [Mul E] (f g : (Fin d → ℝ) → E) :
    cubeToTorus (fun x => f x * g x) = fun x => cubeToTorus f x * cubeToTorus g x := rfl

/-- Pulling a torus function to coordinate space and transferring it back is the identity. -/
theorem cubeToTorus_quotient {d : ℕ} {E : Type*} (f : UnitAddTorus (Fin d) → E) :
    cubeToTorus (fun x => f (torusQuotient d (WithLp.toLp 2 x))) = f := by
  funext x
  exact congrArg f ((cellEquiv d).symm_apply_apply x)

/-- A periodic coordinate function is recovered pointwise after transfer and quotient pullback. -/
theorem cubeToTorus_lift {d : ℕ} {E : Type*} (f : (Fin d → ℝ) → E)
    (hf : ∀ (k : Fin d → ℤ) x, f (x + fun i => (k i : ℝ)) = f x)
    (x : Fin d → ℝ) :
    cubeToTorus f (torusQuotient d (WithLp.toLp 2 x)) = f x := by
  exact ((periodic_pi_iff f).mpr hf).periodize_restrict (WithLp.toLp 2 x)

/-- A smooth periodic cube test has the same values and coordinate derivatives in Euclidean
coordinates. -/
theorem exists_smoothPeriodic_of_cube {d : ℕ} (φ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ)
    (hper : ∀ (k : Fin d → ℤ) x, φ (x + fun i => (k i : ℝ)) = φ x) :
    ∃ ψ : SmoothPeriodic d,
      (∀ x, ψ (WithLp.toLp 2 x) = φ x) ∧
      (∀ i x, partialDeriv i ψ (WithLp.toLp 2 x) =
        fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i)) := by
  let ψ : SmoothPeriodic d :=
    ⟨fun x => φ (WithLp.ofLp x), contDiff_pi_transfer hφ, (periodic_pi_iff φ).mpr hper⟩
  refine ⟨ψ, fun _ => rfl, ?_⟩
  intro i x
  simpa only [partialDeriv, ψ, Pi.basisFun_apply, PiLp.ofLp_single,
    WithLp.ofLp_toLp] using
    fderiv_pi_transfer (hφ.differentiable (by simp))
      (WithLp.toLp 2 x) (EuclideanSpace.single i 1)

/-- A smooth periodic Euclidean test is smooth in the cube's supremum-norm coordinates. -/
theorem SmoothPeriodic.cube_smooth {d : ℕ} (φ : SmoothPeriodic d) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun x : Fin d → ℝ => φ (WithLp.toLp 2 x)) := by
  exact φ.smooth.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff

/-- A smooth periodic Euclidean test has the cube's literal integer-periodicity property. -/
theorem SmoothPeriodic.cube_periodic {d : ℕ} (φ : SmoothPeriodic d) :
    ∀ (k : Fin d → ℤ) x,
      φ (WithLp.toLp 2 (x + fun i => (k i : ℝ))) = φ (WithLp.toLp 2 x) := by
  intro k x
  exact φ.periodic k (WithLp.toLp 2 x)

/-- Coordinate derivatives of smooth tests agree under the two finite-dimensional norms. -/
theorem SmoothPeriodic.cube_partialDeriv {d : ℕ} (φ : SmoothPeriodic d)
    (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i φ (WithLp.toLp 2 x) =
      fderiv ℝ (fun y : Fin d → ℝ => φ (WithLp.toLp 2 y)) x
        (Pi.basisFun ℝ (Fin d) i) := by
  simpa only [partialDeriv, Pi.basisFun_apply, PiLp.ofLp_single,
    WithLp.ofLp_toLp, WithLp.toLp_ofLp] using
    fderiv_pi_transfer (φ.cube_smooth.differentiable (by simp))
      (WithLp.toLp 2 x) (EuclideanSpace.single i 1)

end

end AnalysisBase.Domains
