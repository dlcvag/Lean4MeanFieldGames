/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.Holder.Normed
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Topology.MetricSpace.Holder

/-!
# Normed Hölder space `C^{0,α}`: interface to TauCeti

Thin interface layer re-exporting TauCeti's bundled Banach space `TauCeti.HolderSpace` of bounded
continuous `α`-Hölder functions equipped with the supremum-plus-Hölder norm
`‖f‖ = ‖f‖_∞ + [f]_{C^{0,α}}` (L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.1,
pp. 254–255; D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second
Order*, §4.1), from TauCeti revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`, together with
Lipschitz composition, monotone-exponent inclusion, and pointwise-limit norm preservation.

Per `docs/HOLDER_PLAN.md`, Mathlib's `HolderWith`, `HolderOnWith`, `eHolderNorm`, `nnHolderNorm`,
and `MemHolder` predicates are used directly everywhere that only pointwise/subset Hölder estimates
enter; the bundled `HolderSpace` type is used only where continuous linear operators between
Hölder spaces are needed (as in `CkSpace` and `ParabolicSpace`).

## Main declarations

* `AnalysisBase.Holder.HolderSpace`: global bounded `α`-Hölder Banach space `C^{0,α}(X, Y)`
  (`TauCeti.HolderSpace`).
* `AnalysisBase.Holder.holderSpace_norm_def`, `holderSpace_norm_apply_le`,
  `holderSpace_nnHolderNorm_le`, `holderSpace_dist_apply_le`: norm characterization and bounds.
* `AnalysisBase.Holder.holderSpace_constL`, `holderSpace_evalCLM`, `holderSpace_toBCFCLM`,
  `holderSpace_compBilinear`: continuous linear and bilinear operators.
* `AnalysisBase.Holder.holderSpace_compLipschitz`, `holderSpace_monoExponent`,
  `holderSpace_of_tendsto_of_norm_le`: Lipschitz pullback, exponent monotonicity, and
  pointwise-limit closure with exact norm preservation.
-/

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace AnalysisBase.Holder

noncomputable section

/-- Global bounded continuous `α`-Hölder space `C^{0,α}(X, Y)` equipped with the
supremum-plus-Hölder norm `‖f‖ = ‖f‖_∞ + [f]_{C^{0,α}}` (upstream `TauCeti.HolderSpace`). -/
abbrev HolderSpace (α : ℝ≥0) (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  TauCeti.HolderSpace α X Y

/-- Underlying bounded continuous function of an element of `HolderSpace α X Y`. -/
abbrev holderSpace_toBCF {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) : X →ᵇ Y :=
  f.toBoundedContinuousFunction

/-- Construct an element of `HolderSpace α X Y` from a bounded continuous function satisfying
`MemHolder α`. -/
abbrev holderSpace_ofBCF {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y)) : HolderSpace α X Y :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction f hf

/-- Applying `holderSpace_toBCF` to `holderSpace_ofBCF` recovers the underlying bounded continuous
function. -/
theorem holderSpace_toBCF_ofBCF {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y)) :
    holderSpace_toBCF (holderSpace_ofBCF f hf) = f :=
  TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction f hf

/-- Pointwise coercion of `holderSpace_toBCF` agrees with coercion of `HolderSpace`. -/
theorem holderSpace_toBCF_apply {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) (x : X) :
    holderSpace_toBCF f x = f x :=
  TauCeti.HolderSpace.toBoundedContinuousFunction_apply f x

/-- Functional coercion of `holderSpace_toBCF` equals functional coercion of `HolderSpace`. -/
theorem holderSpace_coe_toBCF {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) :
    (holderSpace_toBCF f : X → Y) = f :=
  TauCeti.HolderSpace.coe_toBoundedContinuousFunction f

/-- Pointwise evaluation of `holderSpace_ofBCF f hf` equals `f x`. -/
theorem holderSpace_ofBCF_apply {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y)) (x : X) :
    holderSpace_ofBCF f hf x = f x :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction_apply f hf x

/-- Extensionality for `HolderSpace α X Y` from pointwise equality. -/
theorem holderSpace_ext {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : HolderSpace α X Y}
    (h : ∀ x, f x = g x) : f = g :=
  TauCeti.HolderSpace.ext h

/-- Injectivity of forgetting the Hölder structure into `X →ᵇ Y`. -/
theorem holderSpace_toBCF_injective {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Function.Injective (holderSpace_toBCF : HolderSpace α X Y → X →ᵇ Y) :=
  TauCeti.HolderSpace.toBoundedContinuousFunction_injective

/-- Every element of `HolderSpace α X Y` is continuous (including at `α = 0`). -/
theorem holderSpace_continuous {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) :
    Continuous (f : X → Y) :=
  f.continuous

/-- Every element of `HolderSpace α X Y` satisfies `MemHolder α`. -/
theorem holderSpace_memHolder {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) :
    MemHolder α (f : X → Y) := by
  rw [← holderSpace_coe_toBCF f]
  exact f.memHolder

/-- Every element of `HolderSpace α X Y` is `HolderWith` its `nnHolderNorm α`. -/
theorem holderSpace_holderWith {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) :
    HolderWith (nnHolderNorm α (f : X → Y)) α (f : X → Y) :=
  (holderSpace_memHolder f).holderWith

/-- Characterization of the `HolderSpace` norm as supremum norm plus `α`-Hölder seminorm. -/
theorem holderSpace_norm_def {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) :
    ‖f‖ = ‖holderSpace_toBCF f‖ + (nnHolderNorm α (f : X → Y) : ℝ) := by
  rw [TauCeti.HolderSpace.norm_def f, holderSpace_coe_toBCF f]

/-- The supremum norm is controlled by the `HolderSpace` norm. -/
theorem holderSpace_norm_toBCF_le {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) :
    ‖holderSpace_toBCF f‖ ≤ ‖f‖ :=
  f.norm_toBoundedContinuousFunction_le

/-- Pointwise norm is controlled by the `HolderSpace` norm: `‖f x‖ ≤ ‖f‖`. -/
theorem holderSpace_norm_apply_le {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) (x : X) :
    ‖f x‖ ≤ ‖f‖ :=
  (holderSpace_toBCF_apply f x ▸ (holderSpace_toBCF f).norm_coe_le_norm x).trans
    (holderSpace_norm_toBCF_le f)

/-- The Hölder seminorm is controlled by the `HolderSpace` norm. -/
theorem holderSpace_nnHolderNorm_le {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) :
    (nnHolderNorm α (f : X → Y) : ℝ) ≤ ‖f‖ := by
  rw [← holderSpace_coe_toBCF f]
  exact f.nnHolderNorm_le

/-- Two-point Hölder difference bound in terms of the `HolderSpace` norm. -/
theorem holderSpace_dist_apply_le {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) (x y : X) :
    dist (f x) (f y) ≤ ‖f‖ * dist x y ^ (α : ℝ) :=
  ((holderSpace_holderWith f).dist_le x y).trans
    (mul_le_mul_of_nonneg_right (holderSpace_nnHolderNorm_le f)
      (Real.rpow_nonneg dist_nonneg _))

/-- Two-point norm difference bound in terms of the `HolderSpace` norm. -/
theorem holderSpace_norm_sub_apply_le {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) (x y : X) :
    ‖f x - f y‖ ≤ ‖f‖ * dist x y ^ (α : ℝ) := by
  simpa only [dist_eq_norm] using holderSpace_dist_apply_le f x y

/-- `HolderSpace α X Y` is complete whenever the codomain `Y` is complete (Banach space). -/
theorem holderSpace_completeSpace (α : ℝ≥0) (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    CompleteSpace (HolderSpace α X Y) :=
  inferInstance

/-- Constant function in `HolderSpace α X Y`. -/
abbrev holderSpace_const {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (c : Y) : HolderSpace α X Y :=
  TauCeti.HolderSpace.const c

/-- Pointwise value of `holderSpace_const`. -/
theorem holderSpace_const_apply {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (c : Y) (x : X) :
    holderSpace_const (α := α) c x = c :=
  rfl

/-- Norm bound `‖holderSpace_const c‖ ≤ ‖c‖`. -/
theorem holderSpace_norm_const_le {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (c : Y) :
    ‖holderSpace_const (α := α) (X := X) c‖ ≤ ‖c‖ :=
  TauCeti.HolderSpace.norm_const_le c

/-- Constant functions embedded via a continuous linear map `constL : Y →L[ℝ] HolderSpace α X Y`.
-/
abbrev holderSpace_constL {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Y →L[ℝ] HolderSpace α X Y :=
  TauCeti.HolderSpace.constL

/-- Evaluation of `holderSpace_constL` equals `holderSpace_const`. -/
theorem holderSpace_constL_apply {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (c : Y) :
    holderSpace_constL (α := α) (X := X) c = holderSpace_const c :=
  rfl

/-- Operator norm bound `‖holderSpace_constL‖ ≤ 1`. -/
theorem holderSpace_norm_constL_le_one {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ‖holderSpace_constL (α := α) (X := X) (Y := Y)‖ ≤ 1 :=
  TauCeti.HolderSpace.norm_constL_le_one

/-- Point evaluation as a continuous linear map `evalCLM x : HolderSpace α X Y →L[ℝ] Y`. -/
abbrev holderSpace_evalCLM {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) : HolderSpace α X Y →L[ℝ] Y :=
  TauCeti.HolderSpace.evalCLM x

/-- Pointwise evaluation of `holderSpace_evalCLM x`. -/
theorem holderSpace_evalCLM_apply {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) (f : HolderSpace α X Y) :
    holderSpace_evalCLM x f = f x :=
  rfl

/-- Operator norm bound `‖holderSpace_evalCLM x‖ ≤ 1`. -/
theorem holderSpace_norm_evalCLM_le_one {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) :
    ‖holderSpace_evalCLM (α := α) (Y := Y) x‖ ≤ 1 :=
  TauCeti.HolderSpace.norm_evalCLM_le_one x

/-- Continuous inclusion from `HolderSpace α X Y` into `BoundedContinuousFunction X Y`. -/
abbrev holderSpace_toBCFCLM {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : HolderSpace α X Y →L[ℝ] (X →ᵇ Y) :=
  TauCeti.HolderSpace.toBoundedContinuousFunctionCLM

/-- Action of `holderSpace_toBCFCLM`. -/
theorem holderSpace_toBCFCLM_apply {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) :
    holderSpace_toBCFCLM f = holderSpace_toBCF f :=
  rfl

/-- Operator norm bound `‖holderSpace_toBCFCLM‖ ≤ 1`. -/
theorem holderSpace_norm_toBCFCLM_le_one {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ‖holderSpace_toBCFCLM (α := α) (X := X) (Y := Y)‖ ≤ 1 :=
  TauCeti.HolderSpace.norm_toBoundedContinuousFunctionCLM_le_one

/-- Bilinear pairing on `HolderSpace` induced by a continuous bilinear map. -/
abbrev holderSpace_compBilinear {α : ℝ≥0} {X E F G : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) :
    HolderSpace α X E →L[ℝ] HolderSpace α X F →L[ℝ] HolderSpace α X G :=
  B.compHolder₂

/-- Pointwise evaluation of `holderSpace_compBilinear`. -/
theorem holderSpace_compBilinear_apply {α : ℝ≥0} {X E F G : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    (f : HolderSpace α X E) (g : HolderSpace α X F) (x : X) :
    holderSpace_compBilinear B f g x = B (f x) (g x) :=
  rfl

/-- Operator norm bound for `holderSpace_compBilinear`. -/
theorem holderSpace_norm_compBilinear_le {α : ℝ≥0} {X E F G : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) :
    ‖holderSpace_compBilinear (α := α) (X := X) B‖ ≤ ‖B‖ :=
  B.norm_compHolder₂_le

/-- Pointwise multiplication formula in `HolderSpace α X A`. -/
theorem holderSpace_mul_apply {α : ℝ≥0} {X A : Type*} [MetricSpace X]
    [NonUnitalNormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (f g : HolderSpace α X A) (x : X) :
    (f * g) x = f x * g x :=
  TauCeti.HolderSpace.mul_apply f g x

/-- Submultiplicativity `‖f * g‖ ≤ ‖f‖ * ‖g‖` in `HolderSpace α X A`. -/
theorem holderSpace_norm_mul_le {α : ℝ≥0} {X A : Type*} [MetricSpace X]
    [NonUnitalNormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (f g : HolderSpace α X A) :
    ‖f * g‖ ≤ ‖f‖ * ‖g‖ :=
  norm_mul_le f g

/-- A Hölder bound stated with `dist` implies Mathlib's `HolderOnWith` predicate. -/
theorem holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s :=
  HolderOnWith.of_dist_le h

/-- Equivalence between `HolderOnWith` and the `dist` inequality on `s`. -/
theorem holderOnWith_iff_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X} :
    HolderOnWith C r f s ↔ ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ) :=
  _root_.holderOnWith_iff_dist_le

/-- Precomposition with a `K`-Lipschitz map defines a bounded linear operator
`HolderSpace α X Y →L[ℝ] HolderSpace α Z Y` for all `α : ℝ≥0`. -/
def holderSpace_compLipschitz {α K : ℝ≥0} {X Z Y : Type*} [MetricSpace X] [MetricSpace Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : Z → X} (hφ : LipschitzWith K φ) :
    HolderSpace α X Y →L[ℝ] HolderSpace α Z Y :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        holderSpace_ofBCF ((holderSpace_toBCF f).compContinuous ⟨φ, hφ.continuous⟩) (by
          have hcomp : HolderWith (nnHolderNorm α (f : X → Y) * K ^ (α : ℝ)) α (f ∘ φ) := by
            simpa only [mul_one] using (holderSpace_holderWith f).comp hφ.holderWith
          have hfn : ((holderSpace_toBCF f).compContinuous ⟨φ, hφ.continuous⟩ : Z → Y) =
              f ∘ φ := by
            ext z
            rw [BoundedContinuousFunction.compContinuous_apply]
            exact holderSpace_toBCF_apply f (φ z)
          rw [hfn]
          exact hcomp.memHolder)
      map_add' := fun f g => holderSpace_ext fun z => by
        rw [TauCeti.HolderSpace.add_apply, holderSpace_ofBCF_apply, holderSpace_ofBCF_apply,
          holderSpace_ofBCF_apply, BoundedContinuousFunction.compContinuous_apply,
          BoundedContinuousFunction.compContinuous_apply,
          BoundedContinuousFunction.compContinuous_apply,
          holderSpace_toBCF_apply, holderSpace_toBCF_apply, holderSpace_toBCF_apply,
          TauCeti.HolderSpace.add_apply]
      map_smul' := fun c f => holderSpace_ext fun z => by
        rw [TauCeti.HolderSpace.smul_apply, RingHom.id_apply, holderSpace_ofBCF_apply,
          holderSpace_ofBCF_apply, BoundedContinuousFunction.compContinuous_apply,
          BoundedContinuousFunction.compContinuous_apply, holderSpace_toBCF_apply,
          holderSpace_toBCF_apply, TauCeti.HolderSpace.smul_apply] }
    (max 1 ((K : ℝ) ^ (α : ℝ))) fun f => by
      have hcomp : HolderWith (nnHolderNorm α (f : X → Y) * K ^ (α : ℝ)) α (f ∘ φ) := by
        simpa only [mul_one] using (holderSpace_holderWith f).comp hφ.holderWith
      have hfn : ((holderSpace_toBCF f).compContinuous ⟨φ, hφ.continuous⟩ : Z → Y) =
          fun z => f (φ z) := by
        ext z
        rw [BoundedContinuousFunction.compContinuous_apply]
        exact holderSpace_toBCF_apply f (φ z)
      let g := holderSpace_ofBCF ((holderSpace_toBCF f).compContinuous ⟨φ, hφ.continuous⟩) (by
        rw [show (fun z => f (φ z)) = f ∘ φ from rfl] at hfn
        rw [hfn]
        exact hcomp.memHolder)
      change ‖g‖ ≤ max 1 ((K : ℝ) ^ (α : ℝ)) * ‖f‖
      have hbcf :
          ‖((holderSpace_toBCF f).compContinuous ⟨φ, hφ.continuous⟩)‖ ≤
            ‖holderSpace_toBCF f‖ :=
        BoundedContinuousFunction.norm_compContinuous_le _ ⟨φ, hφ.continuous⟩
      have hhol :
          (nnHolderNorm α (fun z => f (φ z)) : ℝ) ≤
            (nnHolderNorm α (f : X → Y) : ℝ) * (K : ℝ) ^ (α : ℝ) := by
        exact_mod_cast hcomp.nnholderNorm_le
      rw [holderSpace_norm_def g, ← holderSpace_coe_toBCF g,
        holderSpace_toBCF_ofBCF, hfn, holderSpace_norm_def f]
      nlinarith [le_max_left (1 : ℝ) ((K : ℝ) ^ (α : ℝ)),
        le_max_right (1 : ℝ) ((K : ℝ) ^ (α : ℝ)),
        norm_nonneg (holderSpace_toBCF f),
        NNReal.coe_nonneg (nnHolderNorm α (f : X → Y))]

/-- Pointwise evaluation of `holderSpace_compLipschitz`. -/
theorem holderSpace_compLipschitz_apply {α K : ℝ≥0} {X Z Y : Type*} [MetricSpace X]
    [MetricSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : Z → X} (hφ : LipschitzWith K φ)
    (f : HolderSpace α X Y) (z : Z) :
    holderSpace_compLipschitz hφ f z = f (φ z) :=
  rfl

/-- Operator bound `‖holderSpace_compLipschitz hφ f‖ ≤ max 1 (K ^ α) * ‖f‖`. -/
theorem norm_holderSpace_compLipschitz_le {α K : ℝ≥0} {X Z Y : Type*} [MetricSpace X]
    [MetricSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : Z → X} (hφ : LipschitzWith K φ)
    (f : HolderSpace α X Y) :
    ‖holderSpace_compLipschitz hφ f‖ ≤ max 1 ((K : ℝ) ^ (α : ℝ)) * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (le_trans zero_le_one (le_max_left _ _)) _) (norm_nonneg f))

private theorem holderSpace_postCompCLM_memHolder {α : ℝ≥0} {X Y Z : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) (f : HolderSpace α X Y) :
    MemHolder α (L.compLeftContinuousBounded X (holderSpace_toBCF f) : X → Z) := by
  have hhol : HolderWith (‖L‖₊ * nnHolderNorm α (f : X → Y)) α (L ∘ f) := by
    simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using
      L.lipschitzWith.holderWith.comp (holderSpace_holderWith f)
  have hfn : (L.compLeftContinuousBounded X (holderSpace_toBCF f) : X → Z) = L ∘ f := by
    ext x
    rw [L.compLeftContinuousBounded_apply _ x, holderSpace_toBCF_apply]
    rfl
  rw [hfn]
  exact hhol.memHolder

/-- Postcomposition with a continuous linear map defines a bounded linear operator
`HolderSpace α X Y →L[ℝ] HolderSpace α X Z` for all `α : ℝ≥0`. -/
def holderSpace_postCompCLM {α : ℝ≥0} {X Y Z : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) : HolderSpace α X Y →L[ℝ] HolderSpace α X Z :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        holderSpace_ofBCF (L.compLeftContinuousBounded X (holderSpace_toBCF f))
          (holderSpace_postCompCLM_memHolder L f)
      map_add' := fun f g => holderSpace_ext fun x => by
        rw [TauCeti.HolderSpace.add_apply, holderSpace_ofBCF_apply, holderSpace_ofBCF_apply,
          holderSpace_ofBCF_apply, L.compLeftContinuousBounded_apply,
          L.compLeftContinuousBounded_apply, L.compLeftContinuousBounded_apply,
          holderSpace_toBCF_apply, holderSpace_toBCF_apply, holderSpace_toBCF_apply,
          TauCeti.HolderSpace.add_apply, map_add]
      map_smul' := fun c f => holderSpace_ext fun x => by
        rw [TauCeti.HolderSpace.smul_apply, RingHom.id_apply, holderSpace_ofBCF_apply,
          holderSpace_ofBCF_apply, L.compLeftContinuousBounded_apply,
          L.compLeftContinuousBounded_apply, holderSpace_toBCF_apply, holderSpace_toBCF_apply,
          TauCeti.HolderSpace.smul_apply, map_smul] }
    ‖L‖ fun f => by
      have hhol' : HolderWith (‖L‖₊ * nnHolderNorm α (f : X → Y)) α (L ∘ f) := by
        simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using
          L.lipschitzWith.holderWith.comp (holderSpace_holderWith f)
      have hfn : (L.compLeftContinuousBounded X (holderSpace_toBCF f) : X → Z) = L ∘ f := by
        ext x
        rw [L.compLeftContinuousBounded_apply _ x, holderSpace_toBCF_apply]
        rfl
      let g := holderSpace_ofBCF (L.compLeftContinuousBounded X (holderSpace_toBCF f))
        (holderSpace_postCompCLM_memHolder L f)
      change ‖g‖ ≤ ‖L‖ * ‖f‖
      have hbcf : ‖L.compLeftContinuousBounded X (holderSpace_toBCF f)‖ ≤
          ‖L‖ * ‖holderSpace_toBCF f‖ := by
        refine (BoundedContinuousFunction.norm_le
          (mul_nonneg (norm_nonneg L) (norm_nonneg _))).mpr fun x => ?_
        rw [L.compLeftContinuousBounded_apply, holderSpace_toBCF_apply]
        exact (L.le_opNorm (f x)).trans (mul_le_mul_of_nonneg_left
          (holderSpace_toBCF_apply f x ▸ (holderSpace_toBCF f).norm_coe_le_norm x)
          (norm_nonneg L))
      have hnn : (nnHolderNorm α (fun x => L (f x)) : ℝ) ≤
          ‖L‖ * (nnHolderNorm α (f : X → Y) : ℝ) := by
        exact_mod_cast hhol'.nnholderNorm_le
      rw [holderSpace_norm_def g, ← holderSpace_coe_toBCF g,
        holderSpace_toBCF_ofBCF, hfn, holderSpace_norm_def f]
      exact (add_le_add hbcf hnn).trans (by rw [mul_add])

/-- Pointwise evaluation of `holderSpace_postCompCLM`. -/
theorem holderSpace_postCompCLM_apply {α : ℝ≥0} {X Y Z : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) (f : HolderSpace α X Y) (x : X) :
    holderSpace_postCompCLM L f x = L (f x) := by
  change holderSpace_ofBCF (L.compLeftContinuousBounded X (holderSpace_toBCF f))
    (holderSpace_postCompCLM_memHolder L f) x = L (f x)
  rw [holderSpace_ofBCF_apply, L.compLeftContinuousBounded_apply, holderSpace_toBCF_apply]

/-- Operator norm bound `‖holderSpace_postCompCLM L f‖ ≤ ‖L‖ * ‖f‖`. -/
theorem norm_holderSpace_postCompCLM_le {α : ℝ≥0} {X Y Z : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) (f : HolderSpace α X Y) :
    ‖holderSpace_postCompCLM (α := α) (X := X) L f‖ ≤ ‖L‖ * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _)
      (norm_nonneg f))

/-- A `HolderSpace α X Y` element satisfies `HolderWith` at any smaller exponent `β ≤ α` with
constant `2 * ‖holderSpace_toBCF f‖₊ + nnHolderNorm α f`. -/
theorem holderSpace_holderWith_monoExponent {α β : ℝ≥0} (hβα : β ≤ α) {X Y : Type*}
    [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) :
    HolderWith (2 * ‖holderSpace_toBCF f‖₊ + nnHolderNorm α (f : X → Y)) β (f : X → Y) := by
  refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
  by_cases hd : dist x y ≤ 1
  · have h1 : dist x y ^ (α : ℝ) ≤ dist x y ^ (β : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd β.coe_nonneg (NNReal.coe_le_coe.mpr hβα)
    calc
      dist (f x) (f y) ≤ (nnHolderNorm α (f : X → Y) : ℝ) * dist x y ^ (α : ℝ) :=
        (holderSpace_holderWith f).dist_le x y
      _ ≤ (nnHolderNorm α (f : X → Y) : ℝ) * dist x y ^ (β : ℝ) :=
        mul_le_mul_of_nonneg_left h1 NNReal.zero_le_coe
      _ ≤ ((2 * ‖holderSpace_toBCF f‖₊ + nnHolderNorm α (f : X → Y) : ℝ≥0) : ℝ) *
          dist x y ^ (β : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
        push_cast
        linarith [norm_nonneg (holderSpace_toBCF f)]
  · have hd1 : (1 : ℝ) ≤ dist x y := (lt_of_not_ge hd).le
    have hpow : (1 : ℝ) ≤ dist x y ^ (β : ℝ) := Real.one_le_rpow hd1 β.coe_nonneg
    have hx := (holderSpace_toBCF_apply f x ▸ (holderSpace_toBCF f).norm_coe_le_norm x)
    have hy := (holderSpace_toBCF_apply f y ▸ (holderSpace_toBCF f).norm_coe_le_norm y)
    have htri : dist (f x) (f y) ≤ 2 * ‖holderSpace_toBCF f‖ := by
      rw [dist_eq_norm]
      exact (norm_sub_le (f x) (f y)).trans (by linarith)
    calc
      dist (f x) (f y) ≤ 2 * ‖holderSpace_toBCF f‖ * 1 := by rw [mul_one]; exact htri
      _ ≤ 2 * ‖holderSpace_toBCF f‖ * dist x y ^ (β : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ ((2 * ‖holderSpace_toBCF f‖₊ + nnHolderNorm α (f : X → Y) : ℝ≥0) : ℝ) *
          dist x y ^ (β : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
        push_cast
        linarith [NNReal.coe_nonneg (nnHolderNorm α (f : X → Y))]

/-- Continuous inclusion `HolderSpace α X Y →L[ℝ] HolderSpace β X Y` for exponents `β ≤ α` on
an arbitrary metric space `X`. -/
def holderSpace_monoExponent {α β : ℝ≥0} (hβα : β ≤ α) {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    HolderSpace α X Y →L[ℝ] HolderSpace β X Y :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        holderSpace_ofBCF (holderSpace_toBCF f) (by
          rw [holderSpace_coe_toBCF f]
          exact (holderSpace_holderWith_monoExponent hβα f).memHolder)
      map_add' := fun f g => holderSpace_ext fun x => by
        rw [TauCeti.HolderSpace.add_apply, holderSpace_ofBCF_apply, holderSpace_ofBCF_apply,
          holderSpace_ofBCF_apply, holderSpace_toBCF_apply, holderSpace_toBCF_apply,
          holderSpace_toBCF_apply, TauCeti.HolderSpace.add_apply]
      map_smul' := fun c f => holderSpace_ext fun x => by
        rw [TauCeti.HolderSpace.smul_apply, RingHom.id_apply, holderSpace_ofBCF_apply,
          holderSpace_ofBCF_apply, holderSpace_toBCF_apply, holderSpace_toBCF_apply,
          TauCeti.HolderSpace.smul_apply] }
    3 fun f => by
      let g := holderSpace_ofBCF (holderSpace_toBCF f) (by
        rw [holderSpace_coe_toBCF f]
        exact (holderSpace_holderWith_monoExponent hβα f).memHolder)
      change ‖g‖ ≤ 3 * ‖f‖
      have hhol : (nnHolderNorm β (f : X → Y) : ℝ) ≤
          2 * ‖holderSpace_toBCF f‖ + (nnHolderNorm α (f : X → Y) : ℝ) := by
        exact_mod_cast (holderSpace_holderWith_monoExponent hβα f).nnholderNorm_le
      rw [holderSpace_norm_def g, ← holderSpace_coe_toBCF g,
        holderSpace_toBCF_ofBCF, holderSpace_coe_toBCF, holderSpace_norm_def f]
      linarith [norm_nonneg (holderSpace_toBCF f),
        NNReal.coe_nonneg (nnHolderNorm α (f : X → Y))]

/-- Pointwise evaluation of `holderSpace_monoExponent`. -/
theorem holderSpace_monoExponent_apply {α β : ℝ≥0} (hβα : β ≤ α) {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) (x : X) :
    holderSpace_monoExponent hβα f x = f x :=
  rfl

/-- Operator norm bound `‖holderSpace_monoExponent hβα f‖ ≤ 3 * ‖f‖`. -/
theorem norm_holderSpace_monoExponent_le {α β : ℝ≥0} (hβα : β ≤ α) {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) :
    ‖holderSpace_monoExponent hβα f‖ ≤ 3 * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by norm_num) _)
      (norm_nonneg f))

/-- Pointwise limit of a norm-bounded sequence in `HolderSpace α X Y` with continuous limit lies
in `HolderSpace α X Y` with the same norm bound (`0 ≤ α`). -/
theorem holderSpace_of_tendsto_of_continuous_of_norm_le
    {α : ℝ≥0} {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : ℕ → HolderSpace α X Y} {v : X → Y} (hv : Continuous v) {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ n, ‖u n‖ ≤ M) (htend : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    ∃ w : HolderSpace α X Y, (∀ x, w x = v x) ∧ ‖w‖ ≤ M := by
  have hpt (x : X) : ‖v x‖ ≤ M :=
    le_of_tendsto (tendsto_norm.comp (htend x))
      (Eventually.of_forall fun n => (holderSpace_norm_apply_le (u n) x).trans (hnorm n))
  let vb : X →ᵇ Y := BoundedContinuousFunction.ofNormedAddCommGroup v hv M hpt
  have hvb_le : ‖vb‖ ≤ M := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hv hM hpt
  have hquot (x₀ y z : X) (hyz : y ≠ z) :
      ‖v x₀‖ + dist (v y) (v z) / dist y z ^ (α : ℝ) ≤ M := by
    have hpos : 0 < dist y z ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hyz) _
    have hlim : Tendsto
        (fun n => ‖u n x₀‖ + dist (u n y) (u n z) / dist y z ^ (α : ℝ))
        atTop (𝓝 (‖v x₀‖ + dist (v y) (v z) / dist y z ^ (α : ℝ))) :=
      (tendsto_norm.comp (htend x₀)).add
        (((htend y).dist (htend z)).div_const _)
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have h1 : ‖u n x₀‖ ≤ ‖holderSpace_toBCF (u n)‖ :=
      holderSpace_toBCF_apply (u n) x₀ ▸ (holderSpace_toBCF (u n)).norm_coe_le_norm x₀
    have h2 : dist (u n y) (u n z) / dist y z ^ (α : ℝ) ≤
        (nnHolderNorm α (u n : X → Y) : ℝ) :=
      (div_le_iff₀ hpos).mpr ((holderSpace_holderWith (u n)).dist_le y z)
    exact (add_le_add h1 h2).trans ((holderSpace_norm_def (u n)).symm.trans_le (hnorm n))
  let C₀ : ℝ≥0 := ⟨M - ‖vb‖, sub_nonneg.mpr hvb_le⟩
  have hhol : HolderWith C₀ α (vb : X → Y) := by
    refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun y _ z _ => ?_)
    by_cases hyz : y = z
    · subst hyz
      simp only [dist_self]
      positivity
    · have hpos : 0 < dist y z ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hyz) _
      have hbd : ∀ x₀, ‖vb x₀‖ ≤ M - dist (v y) (v z) / dist y z ^ (α : ℝ) :=
        fun x₀ => le_sub_iff_add_le.mpr (hquot x₀ y z hyz)
      have hnonneg : 0 ≤ M - dist (v y) (v z) / dist y z ^ (α : ℝ) := by
        have hv0 := hbd y
        have : 0 ≤ ‖vb y‖ := norm_nonneg _
        linarith
      have hvb_le' : ‖vb‖ ≤ M - dist (v y) (v z) / dist y z ^ (α : ℝ) :=
        (BoundedContinuousFunction.norm_le hnonneg).mpr hbd
      have hdiv : dist (v y) (v z) / dist y z ^ (α : ℝ) ≤ (C₀ : ℝ) := by
        change dist (v y) (v z) / dist y z ^ (α : ℝ) ≤ M - ‖vb‖
        linarith
      simpa [vb] using (div_le_iff₀ hpos).mp hdiv
  let w := holderSpace_ofBCF vb hhol.memHolder
  have hw_coe : (w : X → Y) = vb := by
    ext x; exact holderSpace_ofBCF_apply vb hhol.memHolder x
  refine ⟨w, fun x => holderSpace_ofBCF_apply vb hhol.memHolder x, ?_⟩
  rw [holderSpace_norm_def w, holderSpace_toBCF_ofBCF, hw_coe]
  have hc : (nnHolderNorm α (vb : X → Y) : ℝ) ≤ (C₀ : ℝ) := by
    exact_mod_cast hhol.nnholderNorm_le
  change (nnHolderNorm α (vb : X → Y) : ℝ) ≤ M - ‖vb‖ at hc
  linarith

/-- Pointwise limit of a norm-bounded sequence in `HolderSpace α X Y` (`0 < α`) automatically
yields continuity of the limit and lies in `HolderSpace α X Y` with the same norm bound. -/
theorem holderSpace_of_tendsto_of_norm_le
    {α : ℝ≥0} (hα : 0 < α) {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : ℕ → HolderSpace α X Y} {v : X → Y} {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ n, ‖u n‖ ≤ M) (htend : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    ∃ w : HolderSpace α X Y, (∀ x, w x = v x) ∧ ‖w‖ ≤ M := by
  have hhol : HolderWith ⟨M, hM⟩ α v := by
    refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
    have hlim : Tendsto (fun n => dist (u n x) (u n y)) atTop (𝓝 (dist (v x) (v y))) :=
      (htend x).dist (htend y)
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    exact (holderSpace_dist_apply_le (u n) x y).trans
      (mul_le_mul_of_nonneg_right (hnorm n) (Real.rpow_nonneg dist_nonneg _))
  exact holderSpace_of_tendsto_of_continuous_of_norm_le (hhol.continuous hα) hM hnorm htend

end

end AnalysisBase.Holder
