/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Sobolev.CylinderGreen
import AnalysisBase.Sobolev.CylinderTraceTheorem
import AnalysisBase.Sobolev.TorusW2p
import AnalysisBase.FunctionalAnalysis.WeakProduct

/-! # Weak spatial Hessian on the cylinder and its limit closure

`HasWeakSpaceHessian f g h`: integrable weak spatial gradient `g i = ∂ᵢf` and weak spatial Hessian
`h i j = ∂ᵢg j` on `(0, T) × 𝕋ᵈ`, with a.e. congruence, uniqueness, Schwarz symmetry
`h i j =ᵐ h j i` (proved against separated smooth periodic tests), and closure of weak spatial and
time derivatives and Hessians under weak and strong `CylinderLp` limits. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderTrace

namespace AnalysisBase.Sobolev.CylinderW2p

noncomputable section

/-! ### Weak spatial Hessian and limit closure -/

/-- Weak first- and second-order spatial derivatives on the cylinder `(0, T) × 𝕋ᵈ`:
`g i = ∂ᵢ f` and `h i j = ∂ᵢ g j`. -/
def HasWeakSpaceHessian {d : ℕ} {T : ℝ} (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ) : Prop :=
  (∀ i, HasWeakSpaceDeriv (T := T) i f (g i)) ∧
    ∀ i j, HasWeakSpaceDeriv (T := T) i (g j) (h i j)

/-- Almost-everywhere congruence on the cylinder preserves `HasWeakSpaceHessian`. -/
theorem hasWeakSpaceHessian_congr {d : ℕ} {T : ℝ}
    {f f' : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g g' : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    {h h' : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : f =ᵐ[cylinderMeasure d T] f')
    (hg : ∀ i, g i =ᵐ[cylinderMeasure d T] g' i)
    (hh : ∀ i j, h i j =ᵐ[cylinderMeasure d T] h' i j) :
    HasWeakSpaceHessian (T := T) f g h ↔ HasWeakSpaceHessian (T := T) f' g' h' :=
  ⟨fun hw => ⟨fun i => (hasWeakSpaceDeriv_congr hf (hg i)).mp (hw.1 i),
      fun i j => (hasWeakSpaceDeriv_congr (hg j) (hh i j)).mp (hw.2 i j)⟩,
   fun hw => ⟨fun i => (hasWeakSpaceDeriv_congr hf (hg i)).mpr (hw.1 i),
      fun i j => (hasWeakSpaceDeriv_congr (hg j) (hh i j)).mpr (hw.2 i j)⟩⟩

/-- Weak spatial gradients and Hessians on the cylinder are unique a.e. -/
theorem hasWeakSpaceHessian_unique {d : ℕ} {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g g' : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    {h h' : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hw : HasWeakSpaceHessian (T := T) f g h)
    (hw' : HasWeakSpaceHessian (T := T) f g' h') :
    (∀ i, g i =ᵐ[cylinderMeasure d T] g' i) ∧
      ∀ i j, h i j =ᵐ[cylinderMeasure d T] h' i j := by
  have hg : ∀ i, g i =ᵐ[cylinderMeasure d T] g' i := fun i => (hw.1 i).unique (hw'.1 i)
  refine ⟨hg, fun i j => ?_⟩
  have hij : HasWeakSpaceDeriv (T := T) i (g j) (h' i j) :=
    (hasWeakSpaceDeriv_congr (hg j) (ae_eq_refl (h' i j))).mpr (hw'.2 i j)
  exact (hw.2 i j).unique hij

/-- Schwarz symmetry of weak spatial second derivatives: `h i j =ᵐ h j i`. -/
theorem hasWeakSpaceHessian_symm {d : ℕ} {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    {h : Fin d → Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hw : HasWeakSpaceHessian (T := T) f g h) (i j : Fin d) :
    h i j =ᵐ[cylinderMeasure d T] h j i := by
  rw [← sub_ae_eq_zero]
  refine ae_eq_zero_of_integral_separated_contDiff_smoothPeriodic
    ((hw.2 i j).2.1.sub (hw.2 j i).2.1) fun η hη _ _ ψ => ?_
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  let φ : C1PeriodicTest d := C1PeriodicTest.separated η hη1 ψ
  have hint_ij := integrable_mul_test (hw.2 i j).2.1 (φ.toCylinder_memLp_top T)
  have hint_ji := integrable_mul_test (hw.2 j i).2.1 (φ.toCylinder_memLp_top T)
  have hstep (a b : Fin d) :
      (∫ z, h a b z * φ.toCylinder z ∂cylinderMeasure d T) =
        ∫ z, f z * (η z.1 * TorusW2p.smoothSecondDerivToTorus b a ψ z.2)
          ∂cylinderMeasure d T := by
    let φa : C1PeriodicTest d :=
      C1PeriodicTest.separated η hη1 (TorusW2p.smoothPartialDeriv a ψ)
    have h1 := (hw.2 a b).2.2 φ
    have h2 := (hw.1 b).2.2 φa
    have hsp1 : φ.spaceDeriv a = φa.toCylinder := by
      ext z
      change (C1PeriodicTest.separated η hη1 ψ).spaceDeriv a z =
        (C1PeriodicTest.separated η hη1 (TorusW2p.smoothPartialDeriv a ψ)).toCylinder z
      rw [C1PeriodicTest.separated_spaceDeriv, C1PeriodicTest.separated_toCylinder]
      rfl
    have hsp2 : ∀ z, φa.spaceDeriv b z =
        η z.1 * TorusW2p.smoothSecondDerivToTorus b a ψ z.2 := fun z => by
      change (C1PeriodicTest.separated η hη1 (TorusW2p.smoothPartialDeriv a ψ)).spaceDeriv b z = _
      rw [C1PeriodicTest.separated_spaceDeriv]
      rfl
    rw [h1, hsp1, h2, neg_neg]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [hsp2 z])
  have heq :
      (∫ z, h i j z * φ.toCylinder z ∂cylinderMeasure d T) =
        ∫ z, h j i z * φ.toCylinder z ∂cylinderMeasure d T := by
    rw [hstep i j, hstep j i]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    rw [TorusW2p.smoothSecondDerivToTorus_comm]
  calc
    ∫ z, (h i j z - h j i z) * (η z.1 * ψ.toTorus z.2) ∂cylinderMeasure d T
        = ∫ z, (h i j z * φ.toCylinder z - h j i z * φ.toCylinder z)
            ∂cylinderMeasure d T := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          change (h i j z - h j i z) * (η z.1 * ψ.toTorus z.2) =
            h i j z * φ.toCylinder z - h j i z * φ.toCylinder z
          rw [C1PeriodicTest.separated_toCylinder]; ring
    _ = (∫ z, h i j z * φ.toCylinder z ∂cylinderMeasure d T) -
          ∫ z, h j i z * φ.toCylinder z ∂cylinderMeasure d T :=
        integral_sub hint_ij hint_ji
    _ = 0 := by rw [heq, sub_self]

/-- Weak spatial derivatives are closed under weak `CylinderLp` limits over any nontrivial filter
and any `1 ≤ p ≤ ∞`. -/
theorem hasWeakSpaceDeriv_of_weak_limit {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l] (i : Fin d)
    {u g : ι → CylinderLp d T p} {v gv : CylinderLp d T p}
    (hw : ∀ n, HasWeakSpaceDeriv (T := T) i (u n) (g n))
    (hu_lim : ∀ F : StrongDual ℝ (CylinderLp d T p), Tendsto (fun n => F (u n)) l (𝓝 (F v)))
    (hg_lim : ∀ F : StrongDual ℝ (CylinderLp d T p),
      Tendsto (fun n => F (g n)) l (𝓝 (F gv))) :
    HasWeakSpaceDeriv (T := T) i v gv := by
  refine ⟨(Lp.memLp v).integrable Fact.out, (Lp.memLp gv).integrable Fact.out, fun φ => ?_⟩
  let Fφ : StrongDual ℝ (CylinderLp d T p) := testPairing φ.toCylinder (φ.toCylinder_memLp_top T)
  let Fdφ : StrongDual ℝ (CylinderLp d T p) :=
    testPairing (φ.spaceDeriv i) (φ.spaceDeriv_memLp_top T i)
  have heq : ∀ n, Fφ (g n) = -(Fdφ (u n)) := fun n => by
    simp only [Fφ, Fdφ, testPairing_apply]
    exact (hw n).2.2 φ
  have h1 : Tendsto (fun n => Fφ (g n)) l (𝓝 (-(Fdφ v))) :=
    (tendsto_congr heq).mpr (hu_lim Fdφ).neg
  have hlim := tendsto_nhds_unique (hg_lim Fφ) h1
  simpa only [Fφ, Fdφ, testPairing_apply] using hlim

/-- Weak time derivatives are closed under weak `CylinderLp` limits over any nontrivial filter and
any `1 ≤ p ≤ ∞`. -/
theorem hasWeakTimeDeriv_of_weak_limit {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l]
    {u ut : ι → CylinderLp d T p} {v vt : CylinderLp d T p}
    (hw : ∀ n, HasWeakTimeDeriv (T := T) (u n) (ut n))
    (hu_lim : ∀ F : StrongDual ℝ (CylinderLp d T p), Tendsto (fun n => F (u n)) l (𝓝 (F v)))
    (hut_lim : ∀ F : StrongDual ℝ (CylinderLp d T p),
      Tendsto (fun n => F (ut n)) l (𝓝 (F vt))) :
    HasWeakTimeDeriv (T := T) v vt := by
  refine ⟨(Lp.memLp v).integrable Fact.out, (Lp.memLp vt).integrable Fact.out, fun φ hφ => ?_⟩
  let Fφ : StrongDual ℝ (CylinderLp d T p) := testPairing φ.toCylinder (φ.toCylinder_memLp_top T)
  let Fdtφ : StrongDual ℝ (CylinderLp d T p) := testPairing φ.timeDeriv (φ.timeDeriv_memLp_top T)
  have heq : ∀ n, Fφ (ut n) = -(Fdtφ (u n)) := fun n => by
    simp only [Fφ, Fdtφ, testPairing_apply]
    exact (hw n).2.2 φ hφ
  have h1 : Tendsto (fun n => Fφ (ut n)) l (𝓝 (-(Fdtφ v))) :=
    (tendsto_congr heq).mpr (hu_lim Fdtφ).neg
  have hlim := tendsto_nhds_unique (hut_lim Fφ) h1
  simpa only [Fφ, Fdtφ, testPairing_apply] using hlim

/-- Weak limits of `CylinderLp` function, gradient, and Hessian classes preserve
`HasWeakSpaceHessian` over any nontrivial filter and any `1 ≤ p ≤ ∞`. -/
theorem hasWeakSpaceHessian_of_weak_limit {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l]
    {u : ι → CylinderLp d T p}
    {g : ι → Fin d → CylinderLp d T p}
    {h : ι → Fin d → Fin d → CylinderLp d T p}
    {v : CylinderLp d T p}
    {gv : Fin d → CylinderLp d T p}
    {hv : Fin d → Fin d → CylinderLp d T p}
    (hw : ∀ n, HasWeakSpaceHessian (T := T) (u n) (fun i => g n i) (fun i j => h n i j))
    (hu_lim : ∀ F : StrongDual ℝ (CylinderLp d T p), Tendsto (fun n => F (u n)) l (𝓝 (F v)))
    (hg_lim : ∀ i (F : StrongDual ℝ (CylinderLp d T p)),
      Tendsto (fun n => F (g n i)) l (𝓝 (F (gv i))))
    (hh_lim : ∀ i j (F : StrongDual ℝ (CylinderLp d T p)),
      Tendsto (fun n => F (h n i j)) l (𝓝 (F (hv i j)))) :
    HasWeakSpaceHessian (T := T) v (fun i => gv i) (fun i j => hv i j) :=
  ⟨fun i => hasWeakSpaceDeriv_of_weak_limit i (fun n => (hw n).1 i) hu_lim (hg_lim i),
   fun i j => hasWeakSpaceDeriv_of_weak_limit i (fun n => (hw n).2 i j)
     (hg_lim j) (hh_lim i j)⟩

/-- Strong limits of `CylinderLp` classes preserve `HasWeakSpaceHessian`. -/
theorem hasWeakSpaceHessian_of_strong_limit {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l]
    {u : ι → CylinderLp d T p}
    {g : ι → Fin d → CylinderLp d T p}
    {h : ι → Fin d → Fin d → CylinderLp d T p}
    {v : CylinderLp d T p}
    {gv : Fin d → CylinderLp d T p}
    {hv : Fin d → Fin d → CylinderLp d T p}
    (hw : ∀ n, HasWeakSpaceHessian (T := T) (u n) (fun i => g n i) (fun i j => h n i j))
    (hu_lim : Tendsto u l (𝓝 v))
    (hg_lim : ∀ i, Tendsto (fun n => g n i) l (𝓝 (gv i)))
    (hh_lim : ∀ i j, Tendsto (fun n => h n i j) l (𝓝 (hv i j))) :
    HasWeakSpaceHessian (T := T) v (fun i => gv i) (fun i j => hv i j) :=
  hasWeakSpaceHessian_of_weak_limit hw
    (fun F => (F.continuous.tendsto v).comp hu_lim)
    (fun i F => (F.continuous.tendsto (gv i)).comp (hg_lim i))
    (fun i j F => (F.continuous.tendsto (hv i j)).comp (hh_lim i j))

/-- Strong limits of `CylinderLp` classes preserve `HasWeakTimeDeriv`. -/
theorem hasWeakTimeDeriv_of_strong_limit {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l]
    {u ut : ι → CylinderLp d T p} {v vt : CylinderLp d T p}
    (hw : ∀ n, HasWeakTimeDeriv (T := T) (u n) (ut n))
    (hu_lim : Tendsto u l (𝓝 v)) (hut_lim : Tendsto ut l (𝓝 vt)) :
    HasWeakTimeDeriv (T := T) v vt :=
  hasWeakTimeDeriv_of_weak_limit hw
    (fun F => (F.continuous.tendsto v).comp hu_lim)
    (fun F => (F.continuous.tendsto vt).comp hut_lim)

end

end AnalysisBase.Sobolev.CylinderW2p
