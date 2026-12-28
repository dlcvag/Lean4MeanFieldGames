/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Second Adjoints and Invertibility of Banach-Space Adjoint Operators

Following Friedman, *Foundations of Modern Analysis* (Dover, 1982), Section 4.13 (printed
pp. 172–173), for normed linear spaces and Banach spaces over `𝕜` (`ℝ` or `ℂ`, modelled by
`RCLike 𝕜`):

* `AnalysisBase.FunctionalAnalysis.second_adjoint_extends` (**Friedman, Theorem 4.13.3**, printed
  p. 172): for a continuous linear operator `T : X →L[𝕜] Y` between normed linear spaces, its
  second Banach adjoint `T** = (T.precomp 𝕜).precomp 𝕜` extends `T` along the canonical bidual
  embeddings `κ_X = NormedSpace.inclusionInDoubleDual 𝕜 X` and
  `κ_Y = NormedSpace.inclusionInDoubleDual 𝕜 Y` (`T** ∘L κ_X = κ_Y ∘L T`); when `X` is reflexive
  (`Function.Surjective κ_X`), every element `Φ` of `X**` comes from a unique `x : X` with
  `T** Φ = κ_Y (T x)`, and `Set.range T** = κ_Y '' Set.range T`.
* `AnalysisBase.FunctionalAnalysis.bounded_inverse_iff_adjoint_bounded_inverse` (**Friedman,
  Theorem 4.13.4**, printed p. 173): for a Banach space `X`, a normed linear space `Y`, and
  `T : X →L[𝕜] Y`, `T` admits a two-sided bounded linear inverse `S : Y →L[𝕜] X` if and only if
  its Banach adjoint `T* = T.precomp 𝕜` admits a two-sided bounded linear inverse
  `R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y`, in which case `R = S.precomp 𝕜`
  (`(T*)⁻¹ = (T⁻¹)*`). Completeness of `Y` is not assumed.

Theorem 4.13.5 (printed p. 173, `closure(R_T) = (N_{T*})^\perp`) is already covered for real normed
spaces by `AnalysisBase.FunctionalAnalysis.orthogonalBilin_ker_precomp_eq_topologicalClosure_range`
in `AnalysisBase.FunctionalAnalysis.ClosedRange`.
-/

open Function Set Topology
open scoped NNReal

namespace AnalysisBase.FunctionalAnalysis

/-- Functoriality of `ContinuousLinearMap.precomp` on compositions: `(B ∘L A)* = A* ∘L B*`. -/
private lemma precomp_comp_strongDual {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (A : X →L[𝕜] Y) (B : Y →L[𝕜] Z) :
    ((B.comp A).precomp 𝕜 : StrongDual 𝕜 Z →L[𝕜] StrongDual 𝕜 X) =
      (A.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).comp
        (B.precomp 𝕜 : StrongDual 𝕜 Z →L[𝕜] StrongDual 𝕜 Y) := by
  ext z' x
  rfl

/-- Functoriality of `ContinuousLinearMap.precomp` on identities: `(id_X)* = id_{X*}`. -/
private lemma precomp_id_strongDual {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    ((ContinuousLinearMap.id 𝕜 X).precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
      ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) := by
  ext x' x
  rfl

/-- Hahn–Banach separation from a closed submodule over `RCLike 𝕜`: if `M` is a closed linear
subspace of `Y` and `y ∉ M`, there exists `y' : StrongDual 𝕜 Y` vanishing on `M` with `y' y ≠ 0`. -/
private lemma exists_strongDual_eq_zero_on_of_notMem {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (M : Submodule 𝕜 Y) (hM : IsClosed (M : Set Y))
    {y : Y} (hy : y ∉ M) :
    ∃ y' : StrongDual 𝕜 Y, (∀ z ∈ M, y' z = 0) ∧ y' y ≠ 0 := by
  have : IsClosed (M : Set Y) := hM
  have hmk_ne : (Submodule.Quotient.mk y : Y ⧸ M) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, -, hgy⟩ :=
    exists_dual_vector 𝕜 (Submodule.Quotient.mk y : Y ⧸ M) (norm_ne_zero_iff.mpr hmk_ne)
  refine ⟨g.comp M.mkQL, fun z hz => ?_, ?_⟩
  · change g (Submodule.Quotient.mk z) = 0
    rw [(Submodule.Quotient.mk_eq_zero M).mpr hz, map_zero]
  · change g (Submodule.Quotient.mk y) ≠ 0
    rw [hgy]
    exact_mod_cast norm_ne_zero_iff.mpr hmk_ne

/-- **Second adjoint extends the operator** (Friedman, Theorem 4.13.3, printed p. 172):
let `X` and `Y` be normed linear spaces over `𝕜` (`ℝ` or `ℂ`) and `T : X →L[𝕜] Y` a bounded linear
operator, with Banach adjoint `T* = (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X)` and second
adjoint `T** = (T*.precomp 𝕜 : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))`.
1. Along the canonical bidual embeddings `κ_X = NormedSpace.inclusionInDoubleDual 𝕜 X` and
   `κ_Y = NormedSpace.inclusionInDoubleDual 𝕜 Y`, `T** ∘L κ_X = κ_Y ∘L T`.
2. If `X` is reflexive (`Function.Surjective κ_X`), then every `Φ` in `X**` corresponds to a unique
   `x : X` with `κ_X x = Φ` and `T** Φ = κ_Y (T x)`, and `Set.range T** = κ_Y '' Set.range T`.

Difference from the source's wording: on p. 172 Friedman defines an operator `S` from `D_S ⊆ X**`
into `Y**` to be an *extension* of `T` when `D_S` contains `κ_X(X)` and `S (κ_X x) = κ_Y (T x)` for
all `x ∈ X`, and writes `S = T` when `D_S = κ_X(X)`. Because `X` and `X**` (and `Y` and `Y**`) have
distinct types in Lean, the extension property is stated directly as the commutation identity
`T** ∘L κ_X = κ_Y ∘L T`, and the reflexive conclusion `T** = T` (meaning `D_{T**} = X** = κ_X(X)`
with `T**` acting as `κ_Y ∘ T ∘ κ_X⁻¹` without assuming `Y` reflexive) is stated via unique
preimages under `κ_X` together with `Set.range T** = κ_Y '' Set.range T`. -/
theorem second_adjoint_extends {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) :
    ((T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).precomp 𝕜 :
        StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)).comp
      (NormedSpace.inclusionInDoubleDual 𝕜 X) =
      (NormedSpace.inclusionInDoubleDual 𝕜 Y).comp T ∧
    (Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) →
      (∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X),
        ∃! x : X, NormedSpace.inclusionInDoubleDual 𝕜 X x = Φ ∧
          ((T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).precomp 𝕜 :
            StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) Φ =
            NormedSpace.inclusionInDoubleDual 𝕜 Y (T x)) ∧
      Set.range
        ((T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).precomp 𝕜 :
          StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)) =
        NormedSpace.inclusionInDoubleDual 𝕜 Y '' Set.range T) := by
  let Tstar : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := T.precomp 𝕜
  let Tstarstar : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    Tstar.precomp 𝕜
  have hcomm : Tstarstar.comp (NormedSpace.inclusionInDoubleDual 𝕜 X) =
      (NormedSpace.inclusionInDoubleDual 𝕜 Y).comp T := by
    ext x y'
    rfl
  refine ⟨hcomm, fun hX => ⟨?_, ?_⟩⟩
  · intro Φ
    obtain ⟨x, rfl⟩ := hX Φ
    have hpt : Tstarstar (NormedSpace.inclusionInDoubleDual 𝕜 X x) =
        NormedSpace.inclusionInDoubleDual 𝕜 Y (T x) :=
      congr_arg (fun L => L x) hcomm
    refine ⟨x, ⟨rfl, hpt⟩, fun x' hx' => ?_⟩
    exact (NormedSpace.inclusionInDoubleDualLi (𝕜 := 𝕜) (E := X)).injective hx'.1
  · ext Ψ
    constructor
    · rintro ⟨Φ, rfl⟩
      obtain ⟨x, rfl⟩ := hX Φ
      refine ⟨T x, ⟨x, rfl⟩, ?_⟩
      exact (congr_arg (fun L => L x) hcomm).symm
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨NormedSpace.inclusionInDoubleDual 𝕜 X x, ?_⟩
      exact congr_arg (fun L => L x) hcomm

/-- **Bounded invertibility of an operator and its Banach adjoint** (Friedman, Theorem 4.13.4,
printed p. 173): let `X` be a Banach space and `Y` a normed linear space over `𝕜` (`ℝ` or `ℂ`), and
let `T : X →L[𝕜] Y` have Banach adjoint `T* = (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X)`.
1. `T` has a bounded two-sided inverse `S : Y →L[𝕜] X` (`S ∘L T = id_X` and `T ∘L S = id_Y`) if and
   only if `T*` has a bounded two-sided inverse `R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y`
   (`R ∘L T* = id_{Y*}` and `T* ∘L R = id_{X*}`).
2. Whenever `S : Y →L[𝕜] X` is a bounded two-sided inverse of `T`, an operator
   `R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y` is a bounded two-sided inverse of `T*` if and only if
   `R = S.precomp 𝕜`, i.e., `(T*)⁻¹ = (T⁻¹)*`.

Difference from the source's wording: in Section 4.6 (printed p. 143) Friedman defines `T⁻¹` as a
partial inverse on `T(X)`, so "has a bounded inverse `T⁻¹` (with domain `Y`)" means that `T` is
bijective onto `Y` and `T⁻¹` belongs to `B(Y, X)`. Here this is expressed directly as existence of
`S : Y →L[𝕜] X` satisfying `S ∘L T = id_X` and `T ∘L S = id_Y` (avoiding junk values of totalized
inverse operations), and `(T⁻¹)* = (T*)⁻¹` is expressed by characterizing `S.precomp 𝕜` as the
unique two-sided bounded inverse of `T*`. -/
theorem bounded_inverse_iff_adjoint_bounded_inverse {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) :
    ((∃ S : Y →L[𝕜] X,
        S.comp T = ContinuousLinearMap.id 𝕜 X ∧ T.comp S = ContinuousLinearMap.id 𝕜 Y) ↔
      ∃ R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y,
        R.comp (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) =
          ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y) ∧
        (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).comp R =
          ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)) ∧
    ∀ (S : Y →L[𝕜] X) (R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y),
      S.comp T = ContinuousLinearMap.id 𝕜 X →
      T.comp S = ContinuousLinearMap.id 𝕜 Y →
      (R.comp (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) =
          ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y) ∧
        (T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X).comp R =
          ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) ↔
        R = (S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y)) := by
  let Tstar : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := T.precomp 𝕜
  have hadj_inv : ∀ S : Y →L[𝕜] X,
      S.comp T = ContinuousLinearMap.id 𝕜 X →
      T.comp S = ContinuousLinearMap.id 𝕜 Y →
      (S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y).comp Tstar =
        ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y) ∧
      Tstar.comp (S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y) =
        ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) := by
    intro S hST hTS
    refine ⟨?_, ?_⟩
    · rw [← precomp_comp_strongDual S T, hTS, precomp_id_strongDual]
    · rw [← precomp_comp_strongDual T S, hST, precomp_id_strongDual]
  have hchar : ∀ (S : Y →L[𝕜] X) (R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y),
      S.comp T = ContinuousLinearMap.id 𝕜 X →
      T.comp S = ContinuousLinearMap.id 𝕜 Y →
      (R.comp Tstar = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y) ∧
        Tstar.comp R = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) ↔
        R = (S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y)) := by
    intro S R hST hTS
    have hSstar := hadj_inv S hST hTS
    refine ⟨fun ⟨hRT, _⟩ => ?_, fun hRS => hRS ▸ hSstar⟩
    let Sstar : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y := S.precomp 𝕜
    calc
      R = R.comp (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)) := (R.comp_id).symm
      _ = R.comp (Tstar.comp Sstar) := by rw [hSstar.2]
      _ = (R.comp Tstar).comp Sstar := (R.comp_assoc Tstar Sstar).symm
      _ = (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y)).comp Sstar := by rw [hRT]
      _ = Sstar := ContinuousLinearMap.id_comp Sstar
  refine ⟨⟨?_, ?_⟩, hchar⟩
  · rintro ⟨S, hST, hTS⟩
    exact ⟨S.precomp 𝕜, hadj_inv S hST hTS⟩
  · rintro ⟨R, hRT, hTR⟩
    let Tstarstar : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
      Tstar.precomp 𝕜
    let Rstar : StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
      R.precomp 𝕜
    have hRstar_left : Rstar.comp Tstarstar =
        ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) := by
      rw [← precomp_comp_strongDual R Tstar, hTR, precomp_id_strongDual]
    have hcomm := (second_adjoint_extends T).1
    have hbound : ∀ x : X, ‖x‖ ≤ ‖Rstar‖ * ‖T x‖ := by
      intro x
      have hx_eq : NormedSpace.inclusionInDoubleDual 𝕜 X x =
          Rstar (NormedSpace.inclusionInDoubleDual 𝕜 Y (T x)) := by
        have h1 : Rstar (Tstarstar (NormedSpace.inclusionInDoubleDual 𝕜 X x)) =
            NormedSpace.inclusionInDoubleDual 𝕜 X x :=
          congr_arg (fun L => L (NormedSpace.inclusionInDoubleDual 𝕜 X x)) hRstar_left
        have h2 : Tstarstar (NormedSpace.inclusionInDoubleDual 𝕜 X x) =
            NormedSpace.inclusionInDoubleDual 𝕜 Y (T x) :=
          congr_arg (fun L => L x) hcomm
        rw [← h1, h2]
      have hnormX : ‖NormedSpace.inclusionInDoubleDual 𝕜 X x‖ = ‖x‖ :=
        (NormedSpace.inclusionInDoubleDualLi (𝕜 := 𝕜) (E := X)).norm_map x
      have hnormY : ‖NormedSpace.inclusionInDoubleDual 𝕜 Y (T x)‖ = ‖T x‖ :=
        (NormedSpace.inclusionInDoubleDualLi (𝕜 := 𝕜) (E := Y)).norm_map (T x)
      calc
        ‖x‖ = ‖NormedSpace.inclusionInDoubleDual 𝕜 X x‖ := hnormX.symm
        _ = ‖Rstar (NormedSpace.inclusionInDoubleDual 𝕜 Y (T x))‖ := by rw [hx_eq]
        _ ≤ ‖Rstar‖ * ‖NormedSpace.inclusionInDoubleDual 𝕜 Y (T x)‖ := Rstar.le_opNorm _
        _ = ‖Rstar‖ * ‖T x‖ := by rw [hnormY]
    have hinj : Injective T := by
      intro x₁ x₂ hTx
      have h0 := hbound (x₁ - x₂)
      rw [map_sub, hTx, sub_self, norm_zero, mul_zero] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    have hanti : AntilipschitzWith ‖Rstar‖₊ T := by
      refine AntilipschitzWith.of_le_mul_dist fun x₁ x₂ => ?_
      change dist x₁ x₂ ≤ ‖Rstar‖ * dist (T x₁) (T x₂)
      simpa only [dist_eq_norm, map_sub] using hbound (x₁ - x₂)
    have hclosed : IsClosed (T.range : Set Y) := by
      change IsClosed (Set.range T)
      exact hanti.isClosed_range T.uniformContinuous
    have hsurj : Surjective T := by
      intro y
      by_contra hy
      have hy_notMem : y ∉ T.range := hy
      obtain ⟨y', hy'_ker, hy'_ne⟩ :=
        exists_strongDual_eq_zero_on_of_notMem T.range hclosed hy_notMem
      have hTstar_zero : Tstar y' = 0 := by
        ext x
        exact hy'_ker (T x) ⟨x, rfl⟩
      have hy'_zero : y' = 0 := by
        have h1 : R (Tstar y') = y' := congr_arg (fun L => L y') hRT
        rw [hTstar_zero, map_zero] at h1
        exact h1.symm
      exact hy'_ne (by simp [hy'_zero])
    let e_lin : X ≃ₗ[𝕜] Y := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
    let S : Y →L[𝕜] X :=
      e_lin.symm.toLinearMap.mkContinuous ‖Rstar‖ fun y => by
        have hTy : T (e_lin.symm y) = y := e_lin.apply_symm_apply y
        simpa only [LinearEquiv.coe_coe, hTy] using hbound (e_lin.symm y)
    refine ⟨S, ?_, ?_⟩
    · ext x
      exact e_lin.symm_apply_apply x
    · ext y
      exact e_lin.apply_symm_apply y

end AnalysisBase.FunctionalAnalysis
