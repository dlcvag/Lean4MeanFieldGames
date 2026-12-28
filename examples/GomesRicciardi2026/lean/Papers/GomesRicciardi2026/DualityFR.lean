/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityConjugate
import AnalysisBase.Convex.FenchelRockafellar
import AnalysisBase.Convex.AffineConstraint
import AnalysisBase.FunctionalAnalysis.CompactC1Space
import AnalysisBase.FunctionalAnalysis.SignedRiesz

/-!
# The Fenchel–Rockafellar step of `dualityA` (paper 1156–1188)

Record: `docs/proposals/GR-DUALITY.md`. The primal space is the Banach space
`C1Space (closedCylinder a b T)` of `C¹` pairs on the closed cylinder (`C¹(Q̄_T)`, with the sup norm
of the function and of its derivative), the dual space is `C(K, ℝ^{N+1})`, and `A = 𝐃` is
`v ↦ (v_t, ∇v)` (`bold`, 1158).

* `Aop`: the operator `𝐃`, a continuous linear map;
* `dual_maximizer`: for any proper convex lower semicontinuous `𝓕` on the primal space with a
  finite point (the paper's `𝓕`, 1144) and a finite lower bound for the primal value, the
  Fenchel–Rockafellar theorem gives a dual maximizer `q`, represented by signed measures
  `ν₀, …, ν_N` (`gap:RMK`, 1196–1211), and **the integral conjugate criterion shows that the
  `ν_i` are absolutely continuous with respect to Lebesgue measure and that
  `∫ [F(m) + m L(w/m)]` is finite**, with `m = -ν₀`, `w = -(ν₁,…,ν_N)` (1255–1262).

What this file does not prove (it is the remainder of `dualityA`, done in the later files
`DualityMain.lean`, `DualityCompetitor.lean` and `DualityAssemble.lean`): that the paper's `𝓕` is
such a functional and the lower bound `hP` (`gap:properness`), the conjugate of `𝓕` (1219–1254),
and the identification of the dual problem with `min 𝓜`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- The primal space `C¹(Q̄_T)`: `C¹` pairs on the closed cylinder. -/
abbrev C1Cyl (a b : Point N) (T : ℝ) : Type :=
  ↥(C1Space (closedCylinder a b T))

/-- The coordinates `(ℓ(1,0), ℓ(0,e₁), …, ℓ(0,e_N))` of a covector on `ℝ × ℝ^N`. -/
def covecCoords (N : ℕ) : ((ℝ × Point N) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ℓ => WithLp.toLp 2 (Fin.cons (ℓ (1, 0)) (fun i => ℓ (0, Pi.single i 1)))
      map_add' := fun ℓ ℓ' => by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i <;> simp
      map_smul' := fun c ℓ => by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i <;> simp }

/-- The operator `𝐃 v = (v_t, ∇v)` from `C¹(Q̄_T)` to `C(Q̄_T; ℝ^{N+1})` (paper 1158). -/
def Aop (a b : Point N) (T : ℝ) :
    C1Cyl a b T →L[ℝ] C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1))) :=
  (ContinuousLinearMap.compLeftContinuous ℝ (CylK a b T) (covecCoords N)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (C1Space (closedCylinder a b T)).subtypeL)

section DualMaximizer

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)

include hp

/-- **The Fenchel–Rockafellar step of `dualityA`, with the integral conjugate** (paper 1183–1262).
Let `𝓕` be any proper, convex, lower semicontinuous function on `C¹(Q̄_T)` whose primal value
`inf (𝓕 v + 𝒢(𝐃 v))` is finite from below (for the paper's `𝓕` these are the content of 1175 and of
`gap:properness`). Then there is a dual maximizer `q`, represented by signed measures
`ν₀,…,ν_N` on `Q̄_T`; its `𝒢`-conjugate is finite, which forces each `ν_i` to be absolutely
continuous with respect to Lebesgue measure and the extended integral of the pointwise conjugate of
the integrand (`conjugate_jG_pointwise`: `F(m) + m L(w/m)` for `m = -ν₀`, `w = -(ν₁,…,ν_N)`) to be
finite (the library's `finite_integral_conjugate_iff`, whose domination hypothesis is
`jG_dominated`). -/
theorem dual_maximizer (f₁ : C1Cyl a b T → EReal) (hf₁ : IsProper f₁)
    (hf₁c : ConvexOn ℝ {v | f₁ v < ⊤} (fun v => (f₁ v).toReal))
    (hf₁l : LowerSemicontinuous f₁)
    (hP : (⊥ : EReal) <
      ⨅ v, f₁ v + ((GG (a := a) (b := b) (T := T) f H (Aop a b T v) : ℝ) : EReal)) :
    ∃ (r' : ℝ) (q' : StrongDual ℝ C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1))))
      (ν : Fin (N + 1) → SignedMeasure (CylK a b T)),
      (∀ u, q' u = ∑ i, ∫ᵛ x, u x i ∂•(ν i)) ∧
      (⨅ v, f₁ v + ((GG (a := a) (b := b) (T := T) f H (Aop a b T v) : ℝ) : EReal)) = r' ∧
      conjugate f₁ (-(q'.comp (Aop a b T))) < ⊤ ∧
      (∀ i, (ν i).totalVariation ≪ muK a b T) ∧
      erealIntegral (muK a b T) (fun x => conjugate
        (fun z => ((jG (a := a) (b := b) (T := T) f H x z : ℝ) : EReal))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))
          (WithLp.toLp 2 (fun i => (ν i).rnDeriv (muK a b T) x)))) < ⊤ ∧
      -conjugate f₁ (-(q'.comp (Aop a b T))) -
        conjugate (fun u => ((GG (a := a) (b := b) (T := T) f H u : ℝ) : EReal)) q' = r' ∧
      ∀ q'' : StrongDual ℝ C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1))),
        -conjugate f₁ (-(q''.comp (Aop a b T))) -
          conjugate (fun u => ((GG (a := a) (b := b) (T := T) f H u : ℝ) : EReal)) q'' ≤ r' := by
  have hGGc := (GG_integrable_continuous hp (T := T)).2
  have hcoe : Continuous (fun u : C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1))) =>
      ((GG (a := a) (b := b) (T := T) f H u : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp hGGc
  have hg : IsProper (fun u : C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1))) =>
      ((GG (a := a) (b := b) (T := T) f H u : ℝ) : EReal)) :=
    ⟨fun u => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hgset : {u : C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1))) |
      ((GG (a := a) (b := b) (T := T) f H u : ℝ) : EReal) < ⊤} = univ := by
    ext u; simp [EReal.coe_lt_top]
  have hgc : ConvexOn ℝ {u : C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1))) |
      ((GG (a := a) (b := b) (T := T) f H u : ℝ) : EReal) < ⊤}
      (fun u => (((GG (a := a) (b := b) (T := T) f H u : ℝ) : EReal)).toReal) := by
    rw [hgset]
    simpa using GG_convexOn hp (T := T)
  obtain ⟨v₀, hv₀⟩ := hf₁.2
  obtain ⟨r', q', hr1, hr2, hr3, hr4, hr5, hr6⟩ := fenchel_rockafellar f₁ _ hf₁ hg hf₁c hgc hf₁l
    hcoe.lowerSemicontinuous (Aop a b T)
    ⟨v₀, lt_top_iff_ne_top.mpr hv₀, EReal.coe_lt_top _, hcoe.continuousAt⟩ hP
  obtain ⟨ν, hν, -⟩ := coordinate_riesz_representation (N + 1) q'
  have hjmeas : ∀ z, AEStronglyMeasurable (fun x => jG (a := a) (b := b) (T := T) f H x z)
      (muK a b T) := fun z =>
    ((jG_measurable hp (T := T)).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hfin := (finite_integral_conjugate_iff (muK a b T)
    (fun x z => jG (a := a) (b := b) (T := T) f H x z) hjmeas
    (Eventually.of_forall (jG_continuous hp)) (jG_dominated hp (T := T)) q' ν hν).mp hr3
  exact ⟨r', q', ν, hν, hr1, hr2, hfin.1, hfin.2, hr4, hr5⟩

end DualMaximizer

/-- The test class of the constraint `v(T,·) = u_T`: `C¹` pairs vanishing on the top `t = T`
(the `ξ` with `ξ(T,·) = 0` of 489–492, restricted to `C¹`: `gap:affine-tests`). -/
def topVanish (a b : Point N) (T : ℝ) : Submodule ℝ (C1Cyl a b T) where
  carrier := {v | ∀ z : CylK a b T, z.1.1 = T → v.1.1 z = 0}
  add_mem' := fun {v w} hv hw z hz => by simp [hv z hz, hw z hz]
  zero_mem' := fun z _ => rfl
  smul_mem' := fun c v hv z hz => by simp [hv z hz]

theorem isClosed_topVanish (a b : Point N) (T : ℝ) :
    IsClosed (topVanish a b T : Set (C1Cyl a b T)) := by
  have : (topVanish a b T : Set (C1Cyl a b T)) =
      ⋂ z : CylK a b T, {v : C1Cyl a b T | z.1.1 = T → v.1.1 z = 0} := by
    ext v; simp [topVanish]
  rw [this]
  refine isClosed_iInter fun z => ?_
  by_cases hz : z.1.1 = T
  · simp only [hz, forall_const]
    exact isClosed_eq ((ContinuousMap.evalCLM ℝ z).continuous.comp
      (continuous_fst.comp continuous_subtype_val)) continuous_const
  · simp [hz]

section Affine

open scoped Classical

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)

include hp

/-- **`dualityA`, abstract affine form** (paper 1144, 1183–1262, with `gap:affine-tests`). Let
`x₀ ∈ C¹(Q̄_T)` be the terminal datum (`v(t,x) = u_T(x)`) and `Λ` a continuous linear functional on
`C¹(Q̄_T)` (the paper's `v ↦ ∫ v(0,x) m₀ + ∫∫ j v`; `-Λ` is the affine part of `𝓕`). For
`𝓕(v) = -Λ v` on `v - x₀ ∈ {ξ(T,·) = 0}` and `+∞` otherwise, and a finite lower bound of the
primal value, the dual maximizer `q` represented by `ν` satisfies
`q(𝐃ξ) = Λ ξ` for every `C¹` test `ξ` with `ξ(T,·) = 0` — the weak form of the continuity
equation with smooth tests (the conjugate of `𝓕` is finite iff this holds, 1219–1254) — and
the extended integral of `F(m) + m L(w/m)` is finite. -/
theorem dual_maximizer_affine (Λ : StrongDual ℝ (C1Cyl a b T)) (x₀ : C1Cyl a b T)
    (hP : (⊥ : EReal) < ⨅ v, (if v - x₀ ∈ topVanish a b T then (((-Λ) v : ℝ) : EReal) else ⊤) +
      ((GG (a := a) (b := b) (T := T) f H (Aop a b T v) : ℝ) : EReal)) :
    ∃ (r' : ℝ) (q' : StrongDual ℝ C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1))))
      (ν : Fin (N + 1) → SignedMeasure (CylK a b T)),
      (∀ u, q' u = ∑ i, ∫ᵛ x, u x i ∂•(ν i)) ∧
      (∀ ξ ∈ topVanish a b T, q' (Aop a b T ξ) = Λ ξ) ∧
      (∀ i, (ν i).totalVariation ≪ muK a b T) ∧
      erealIntegral (muK a b T) (fun x => conjugate
        (fun z => ((jG (a := a) (b := b) (T := T) f H x z : ℝ) : EReal))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))
          (WithLp.toLp 2 (fun i => (ν i).rnDeriv (muK a b T) x)))) < ⊤ ∧
      (⨅ v, (if v - x₀ ∈ topVanish a b T then (((-Λ) v : ℝ) : EReal) else ⊤) +
        ((GG (a := a) (b := b) (T := T) f H (Aop a b T v) : ℝ) : EReal)) = r' ∧
      (((q' (Aop a b T x₀) - Λ x₀ : ℝ) : EReal)) -
        conjugate (fun u => ((GG (a := a) (b := b) (T := T) f H u : ℝ) : EReal)) q' = r' := by
  classical
  obtain ⟨hprop, hlsc, hconv⟩ := affine_constraint_proper_closed_convex (topVanish a b T)
    (isClosed_topVanish a b T) x₀ (-Λ) 0
  simp only [add_zero] at hprop hlsc hconv
  obtain ⟨r', q', ν, hν, hr, hf, hacν, hint, hr4, -⟩ := dual_maximizer hp
    (fun v => if v - x₀ ∈ topVanish a b T then (((-Λ) v : ℝ) : EReal) else ⊤) hprop hconv hlsc hP
  have hconj : conjugate (fun v => if v - x₀ ∈ topVanish a b T then (((-Λ) v : ℝ) : EReal) else ⊤)
      (-(q'.comp (Aop a b T))) = if ∀ v ∈ topVanish a b T, (-(q'.comp (Aop a b T))) v = (-Λ) v
        then ((((-(q'.comp (Aop a b T))) - (-Λ)) x₀ - 0 : ℝ) : EReal) else ⊤ := by
    have := affine_constraint_conjugate (topVanish a b T) x₀ (-Λ) (-(q'.comp (Aop a b T))) 0
    simpa only [add_zero] using this
  have hcond : ∀ v ∈ topVanish a b T, (-(q'.comp (Aop a b T))) v = (-Λ) v := by
    by_contra hcon
    rw [hconj, ite_eq_right hcon] at hf
    exact lt_irrefl _ hf
  refine ⟨r', q', ν, hν, fun ξ hξ => ?_, hacν, hint, hr, ?_⟩
  · have := hcond ξ hξ
    simp only [neg_apply, ContinuousLinearMap.comp_apply] at this
    linarith
  · rw [hconj, ite_eq_left hcond] at hr4
    have hy : q' (Aop a b T x₀) - Λ x₀ =
        -(((-(q'.comp (Aop a b T))) - (-Λ)) x₀ - 0) := by
      simp only [sub_apply, neg_apply,
        ContinuousLinearMap.comp_apply]
      ring
    rw [hy, EReal.coe_neg]
    exact hr4

end Affine

end GomesRicciardiChallenge
