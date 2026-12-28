/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorus
import AnalysisBase.Sobolev.Torus

/-!
# Weak derivatives and Sobolev functions on the cube and torus

The cube formulation uses the supremum-norm coordinate space, the half-open cube `[0,1)^d`,
and smooth integer-periodic tests. The function and weak derivative need not be periodic:
only their almost-everywhere classes on the cube enter the bridge. Integrability of the
function is explicit in the weak-derivative equivalence. Conversely, torus Sobolev classes
have globally measurable, integer-periodic coordinate representatives.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.Torus

noncomputable section

/-- For an integrable function, the cube test equation is exactly the torus weak derivative.
The cube predicate requires only the derivative to be in L¹; integrability of the function
is the separate hypothesis `hf`. No periodicity of either representative is needed. -/
theorem hasWeakDeriv_cubeToTorus_iff {d : ℕ} {i : Fin d}
    {f g : (Fin d → ℝ) → ℝ}
    (hf : Integrable f
      (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1))) :
    HasWeakDeriv i (cubeToTorus f) (cubeToTorus g) ↔
      MemLp g 1 (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) ∧
      ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ →
        (∀ (k : Fin d → ℤ) x, φ (x + fun j => (k j : ℝ)) = φ x) →
        (∫ x, g x * φ x
          ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) =
          -(∫ x, f x * fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i)
            ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
  constructor
  · intro h
    refine ⟨(cubeToTorus_memLp_iff g 1).mp (memLp_one_iff_integrable.mpr h.2.1), ?_⟩
    intro φ hφ hper
    obtain ⟨ψ, hψ, hψderiv⟩ := exists_smoothPeriodic_of_cube φ hφ hper
    have heq := h.integral_eq ψ
    change (∫ x, cubeToTorus (fun y => g y * ψ (WithLp.toLp 2 y)) x ∂torusMeasure d) =
      -(∫ x, cubeToTorus (fun y => f y * partialDeriv i ψ (WithLp.toLp 2 y)) x
        ∂torusMeasure d) at heq
    rw [cubeToTorus_integral, cubeToTorus_integral] at heq
    simpa only [hψ, hψderiv] using heq
  · intro h
    apply hasWeakDeriv_of_integral_eq ((cubeToTorus_integrable_iff f).mpr hf)
      ((memLp_one_iff_integrable).mp ((cubeToTorus_memLp_iff g 1).mpr h.1))
    intro ψ
    have heq := h.2 (fun x => ψ (WithLp.toLp 2 x)) ψ.cube_smooth ψ.cube_periodic
    change (∫ x, cubeToTorus (fun y => g y * ψ (WithLp.toLp 2 y)) x ∂torusMeasure d) =
      -(∫ x, cubeToTorus (fun y => f y * partialDeriv i ψ (WithLp.toLp 2 y)) x
        ∂torusMeasure d)
    rw [cubeToTorus_integral, cubeToTorus_integral]
    simpa only [ψ.cube_partialDeriv] using heq

/-- Cube Lp data and its coordinate weak derivatives define a torus Sobolev element,
with the prescribed value and gradient representatives. This includes `p = ∞`. -/
theorem exists_w1p_of_cube {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : (Fin d → ℝ) → ℝ) (Du : (Fin d → ℝ) → (Fin d → ℝ))
    (hu : MemLp u p
      (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)))
    (hDu : ∀ i, MemLp (fun x => Du x i) p
      (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)))
    (hweak : ∀ i,
      MemLp (fun x => Du x i) 1
        (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) ∧
      ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ →
        (∀ (k : Fin d → ℤ) x, φ (x + fun j => (k j : ℝ)) = φ x) →
        (∫ x, Du x i * φ x
          ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) =
          -(∫ x, u x * fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i)
            ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1))) :
    ∃ U : W1p d p,
      value U =ᵐ[torusMeasure d] cubeToTorus u ∧
        ∀ i, gradient i U =ᵐ[torusMeasure d] cubeToTorus (fun x => Du x i) := by
  have htu := (cubeToTorus_memLp_iff u p).mpr hu
  have htDu := fun i => (cubeToTorus_memLp_iff (fun x => Du x i) p).mpr (hDu i)
  have hui := (cubeToTorus_integrable_iff u).mp (htu.integrable (Fact.out : 1 ≤ p))
  let U := ofWeakGradient (cubeToTorus u) (fun i => cubeToTorus (fun x => Du x i))
    htu htDu (fun i => (hasWeakDeriv_cubeToTorus_iff hui).mpr (hweak i))
  exact ⟨U, MemLp.coeFn_toLp htu, fun i => MemLp.coeFn_toLp (htDu i)⟩

/-- Every torus Sobolev element admits globally measurable, integer-periodic cube
representatives for its value and all weak derivatives, with the literal cube test equation. -/
theorem exists_periodic_cube_representatives {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : W1p d p) :
    ∃ (u : (Fin d → ℝ) → ℝ) (Du : (Fin d → ℝ) → (Fin d → ℝ)),
      Measurable u ∧ Measurable Du ∧
      (∀ (k : Fin d → ℤ) x, u (x + fun j => (k j : ℝ)) = u x) ∧
      (∀ (k : Fin d → ℤ) x, Du (x + fun j => (k j : ℝ)) = Du x) ∧
      MemLp u p (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) ∧
      (∀ i, MemLp (fun x => Du x i) p
        (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1))) ∧
      (∀ i,
        MemLp (fun x => Du x i) 1
          (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) ∧
        ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ →
          (∀ (k : Fin d → ℤ) x, φ (x + fun j => (k j : ℝ)) = φ x) →
          (∫ x, Du x i * φ x
            ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) =
            -(∫ x, u x * fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i)
              ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1))) ∧
      value U =ᵐ[torusMeasure d] cubeToTorus u ∧
      ∀ i, gradient i U =ᵐ[torusMeasure d] cubeToTorus (fun x => Du x i) := by
  let u : (Fin d → ℝ) → ℝ := fun x => value U (torusQuotient d (WithLp.toLp 2 x))
  let Du : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun x i => gradient i U (torusQuotient d (WithLp.toLp 2 x))
  have hquot : Measurable (fun x : Fin d → ℝ => torusQuotient d (WithLp.toLp 2 x)) :=
    Measurable.of_eval (fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i))
  have hum : Measurable u := (Lp.stronglyMeasurable (value U)).measurable.comp hquot
  have hDum : Measurable Du := Measurable.of_eval fun i =>
    (Lp.stronglyMeasurable (gradient i U)).measurable.comp hquot
  have hup : ∀ (k : Fin d → ℤ) x, u (x + fun j => (k j : ℝ)) = u x := by
    intro k x
    exact congrArg (fun y => value U y) (torusQuotient_integer d (WithLp.toLp 2 x) k)
  have hDup : ∀ (k : Fin d → ℤ) x, Du (x + fun j => (k j : ℝ)) = Du x := by
    intro k x
    funext i
    exact congrArg (fun y => gradient i U y)
      (torusQuotient_integer d (WithLp.toLp 2 x) k)
  have heu : cubeToTorus u = (value U : UnitAddTorus (Fin d) → ℝ) :=
    cubeToTorus_quotient (value U)
  have heDu (i : Fin d) :
      cubeToTorus (fun x => Du x i) = (gradient i U : UnitAddTorus (Fin d) → ℝ) :=
    cubeToTorus_quotient (gradient i U)
  have htu : MemLp (cubeToTorus u) p (torusMeasure d) := heu.symm ▸ Lp.memLp (value U)
  have htDu (i : Fin d) : MemLp (cubeToTorus (fun x => Du x i)) p (torusMeasure d) :=
    (heDu i).symm ▸ Lp.memLp (gradient i U)
  have hui := (cubeToTorus_integrable_iff u).mp (htu.integrable (Fact.out : 1 ≤ p))
  refine ⟨u, Du, hum, hDum, hup, hDup, (cubeToTorus_memLp_iff u p).mp htu,
    (fun i => (cubeToTorus_memLp_iff (fun x => Du x i) p).mp (htDu i)), ?_,
    Eventually.of_forall (congrFun heu.symm),
    fun i => Eventually.of_forall (congrFun (heDu i).symm)⟩
  intro i
  apply (hasWeakDeriv_cubeToTorus_iff hui).mp
  rw [heu, heDu]
  exact hasWeakDeriv U i

end

end AnalysisBase.Sobolev.Torus
