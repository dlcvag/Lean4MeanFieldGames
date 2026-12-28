/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.EuclideanBridge
import Papers.GomesRicciardi2026.Exponents
import AnalysisBase.Convex.ActionConjugate
import AnalysisBase.Convex.PowerConjugate
import AnalysisBase.Convex.ConjugateOptimizer
import AnalysisBase.Convex.StrictMonotoneGradient

/-!
# Facts about `H^*` (paper `rem21`, `lem:strictHstar`, `hp:CC`)

Record: `docs/proposals/GR-DUALITY.md`. The Legendre transform `Hstar` of the challenge is
the real supremum `⨆ q, q ⬝ p - H x q`. Under the growth assumption `item2` of `Hypothesis` this
supremum is bounded and equals the extended-real Fenchel conjugate of the library
(`conjugate_eq_Hstar`); the library's results on power conjugates and optimizers then give, at every
point `x` of the open box:

* `Hstar_bddAbove`: the supremum is bounded;
* `Hstar_growth`: `K⁻¹ |p|^{r'} - K ≤ H^*(x,p) ≤ K (|p|^{r'} + 1)` with `K` independent of `x`
  (`rem21`, 635);
* `Hstar_strictConvexOn`: `H^*(x, ·)` is strictly convex (`lem:strictHstar`, 588–599, which in
  the paper is for strictly convex differentiable `Φ`; here it is the case of full-space coercive
  `H`, the only case used: see `GR-CONJ-DOMAIN`);
* `Hstar_inverse_gradient`: for each `p` there is a unique `q` with `H_p(x,q) = p`, and then
  `H^*(x,p) = q ⬝ p - H(x,q)` and `∇_p H^*(x,p) = q` (`rem21`, 633, `hp:CC`, 565).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- `H x` as a function on `EuclideanSpace`. -/
def HE (H : Point N → Point N → ℝ) (x : Point N) (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  H x (WithLp.ofLp v)

theorem HE_toE (H : Point N → Point N → ℝ) (x p : Point N) : HE H x (toE p) = H x p := rfl

/-- The growth bounds of `item2` in `EuclideanSpace` form. -/
theorem HE_growth (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (v : EuclideanSpace ℝ (Fin N)) :
    C⁻¹ * ‖v‖ ^ r - C ≤ HE H x v ∧ HE H x v ≤ C * (‖v‖ ^ r + 1) := by
  have := hp.H_growth x hx (WithLp.ofLp v)
  rw [vnorm_eq_norm] at this
  exact this

/-- `Hstar H x p` is the extended-real conjugate, once the supremum is bounded above. -/
theorem conjugate_eq_Hstar (H : Point N → Point N → ℝ) (x p : Point N)
    (hb : BddAbove (range fun q : Point N => q ⬝ p - H x q)) :
    conjugate (fun v : EuclideanSpace ℝ (Fin N) => ((HE H x v : ℝ) : EReal))
      (innerSL ℝ (toE p)) = ((Hstar H x p : ℝ) : EReal) := by
  unfold conjugate
  have key : ∀ v : EuclideanSpace ℝ (Fin N),
      ((innerSL ℝ (toE p)) v : EReal) - ((HE H x v : ℝ) : EReal) =
        ((((WithLp.ofLp v) ⬝ p) - H x (WithLp.ofLp v) : ℝ) : EReal) := by
    intro v
    rw [← EReal.coe_sub, innerSL_apply_apply]
    change ((inner ℝ (toE p) v - H x (WithLp.ofLp v) : ℝ) : EReal) = _
    rw [show inner ℝ (toE p) v = (WithLp.ofLp v) ⬝ p from inner_toE p (WithLp.ofLp v)]
  simp_rw [key]
  refine iSup_coe_eq_of_bounds _ _ (fun v => ?_) (fun c hc => ?_)
  · exact le_ciSup hb (WithLp.ofLp v)
  · obtain ⟨q', hq'⟩ := exists_lt_of_lt_ciSup hc
    exact ⟨toE q', hq'⟩

/-- `Hstar` is the extended-real conjugate and is bounded: the supremum defining it is bounded
above, with a bound independent of `x` (`rem21`). -/
theorem Hstar_growth_bddAbove (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ boxOpen a b, ∀ p : Point N,
      BddAbove (range fun y : Point N => y ⬝ p - H x y) ∧
      K⁻¹ * vnorm p ^ conjExp r - K ≤ Hstar H x p ∧
      Hstar H x p ≤ K * (vnorm p ^ conjExp r + 1) := by
  obtain ⟨K, hK, hKb⟩ := conjugate_power_bounds
    (fun (z : ↥(boxOpen a b)) (v : EuclideanSpace ℝ (Fin N)) => HE H z.1 v) r C hp.r_gt hp.C_pos
    (fun z v => HE_growth hp z.2 v)
  refine ⟨K, hK, fun x hx p => ?_⟩
  obtain ⟨h1, h2⟩ := hKb ⟨x, hx⟩ (innerSL ℝ (toE p))
  have hb : BddAbove (range fun y : Point N => y ⬝ p - H x y) := by
    refine ⟨K * (‖innerSL ℝ (toE p)‖ ^ (r / (r - 1)) + 1), ?_⟩
    rintro _ ⟨y, rfl⟩
    have hle : ((innerSL ℝ (toE p) (toE y) : ℝ) : EReal) - ((HE H x (toE y) : ℝ) : EReal) ≤
        conjugate (fun v => ((HE H ((⟨x, hx⟩ : ↥(boxOpen a b)) : Point N) v : ℝ) : EReal))
          (innerSL ℝ (toE p)) := le_iSup (fun v => ((innerSL ℝ (toE p) v : ℝ) : EReal) -
            ((HE H x v : ℝ) : EReal)) (toE y)
    have := hle.trans h2
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, innerSL_apply_apply, inner_toE] at this
    exact this
  refine ⟨hb, ?_⟩
  have hc := conjugate_eq_Hstar H x p hb
  rw [hc] at h1 h2
  rw [innerSL_apply_norm, ← vnorm_eq_norm] at h1 h2
  exact ⟨EReal.coe_le_coe_iff.mp h1, EReal.coe_le_coe_iff.mp h2⟩

/-- The bounded supremum for a given `x` in the open box. -/
theorem Hstar_bddAbove (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (p : Point N) :
    BddAbove (range fun y : Point N => y ⬝ p - H x y) := by
  obtain ⟨K, _, hK⟩ := Hstar_growth_bddAbove hp
  exact (hK x hx p).1

/-- `Hstar` is the extended-real conjugate at every `p`, for `x` in the open box. -/
theorem conjugate_eq_Hstar' (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (p : Point N) :
    conjugate (fun v : EuclideanSpace ℝ (Fin N) => ((HE H x v : ℝ) : EReal))
      (innerSL ℝ (toE p)) = ((Hstar H x p : ℝ) : EReal) :=
  conjugate_eq_Hstar H x p (Hstar_bddAbove hp hx p)

/-- `H x` is strictly convex on `EuclideanSpace`. -/
theorem HE_strictConvexOn (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) : StrictConvexOn ℝ univ (HE H x) :=
  strictConvexOn_comp_linearEquiv (toEquiv N).symm (φ := H x) (hp.H_strictConvex x hx)

/-- The continuous linear map `ofLp`. -/
def ofLpCLM (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] Point N :=
  (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap

/-- The continuous linear map `toE`. -/
def toECLM (N : ℕ) : Point N →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap

@[simp] theorem ofLpCLM_apply (v : EuclideanSpace ℝ (Fin N)) : ofLpCLM N v = WithLp.ofLp v := rfl

@[simp] theorem toECLM_apply (p : Point N) : toECLM N p = toE p := rfl

theorem HE_eq_comp (H : Point N → Point N → ℝ) (x : Point N) : HE H x = H x ∘ ofLpCLM N := rfl

/-- `H x` is differentiable on `EuclideanSpace`. -/
theorem HE_differentiable (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) : Differentiable ℝ (HE H x) := fun v =>
  ((hp.H_deriv x hx (WithLp.ofLp v)).comp v (ofLpCLM N).hasFDerivAt).differentiableAt

/-- The derivative of `HE` in terms of `Hp`. -/
theorem HE_hasFDerivAt (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (v : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (HE H x) ((dotFunctional (Hp x (WithLp.ofLp v))).comp (ofLpCLM N)) v :=
  (hp.H_deriv x hx (WithLp.ofLp v)).comp v (ofLpCLM N).hasFDerivAt

/-- `H^*(x, ·)` is strictly convex (`lem:strictHstar` for the full-space coercive `H`, 588–599;
`rem21`, 633). -/
theorem Hstar_strictConvexOn (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) : StrictConvexOn ℝ univ (Hstar H x) := by
  obtain ⟨hsc, -⟩ := conjugate_optimizer (HE H x) r C hp.r_gt hp.C_pos (HE_strictConvexOn hp hx)
    (HE_differentiable hp hx) (fun v => (HE_growth hp hx v).1)
  have key : Hstar H x = fun p => (fun p' : EuclideanSpace ℝ (Fin N) =>
      (conjugate (fun v => ((HE H x v : ℝ) : EReal)) (innerSL ℝ p')).toReal) (toEquiv N p) := by
    funext p
    beta_reduce
    rw [toEquiv_apply, conjugate_eq_Hstar' hp hx p, EReal.toReal_coe]
  rw [key]
  exact strictConvexOn_comp_linearEquiv (toEquiv N) hsc

theorem dotFunctional_apply (q w : Point N) : dotFunctional q w = q ⬝ w := by
  simp [dotFunctional, dotProduct]

/-- `H_p(x, ·)` is injective: `H(x, ·)` is strictly convex and differentiable. -/
theorem Hp_injective (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) {y y' : Point N} (h : Hp x y = Hp x y') : y = y' := by
  by_contra hne
  have := gradient_strictMono_dotProduct_of_strictConvexOn (hp.H_strictConvex x hx)
    (mem_univ y) (mem_univ y') hne (hp.H_deriv x hx y) (hp.H_deriv x hx y')
  rw [h, sub_self, zero_dotProduct] at this
  exact lt_irrefl _ this

/-- **Inverse gradients** (`rem21`, 633; `hp:CC`, 565). For every `p` there is exactly one `y` with
`H_p(x,y) = p`; for it, `H^*(x,p) = y ⬝ p - H(x,y)` and `∇_p H^*(x,p) = y`. -/
theorem Hstar_inverse_gradient (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (p : Point N) :
    ∃! y : Point N, Hp x y = p ∧ Hstar H x p = y ⬝ p - H x y ∧
      HasFDerivAt (Hstar H x) (dotFunctional y) p := by
  obtain ⟨-, hopt⟩ := conjugate_optimizer (HE H x) r C hp.r_gt hp.C_pos (HE_strictConvexOn hp hx)
    (HE_differentiable hp hx) (fun v => (HE_growth hp hx v).1)
  obtain ⟨v, ⟨hv1, hv2, hv3⟩, -⟩ := hopt (toE p)
  have hHp : Hp x (WithLp.ofLp v) = p := by
    have h1 := (HE_hasFDerivAt hp hx v).unique hv2
    ext i
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ => L (toE (Pi.single i 1))) h1
    simp only [ContinuousLinearMap.comp_apply, ofLpCLM_apply, dotFunctional_apply,
      innerSL_apply_apply] at h2
    have h3 : (Hp x (WithLp.ofLp v)) ⬝ (Pi.single i 1 : Point N) = Hp x (WithLp.ofLp v) i := by
      rw [dotProduct_single, mul_one]
    have h4 : inner ℝ (toE p) (toE (Pi.single i 1 : Point N)) = p i := by
      rw [inner_toE, single_dotProduct, one_mul]
    have h5 : WithLp.ofLp (toE (Pi.single i 1 : Point N)) = (Pi.single i 1 : Point N) := rfl
    rw [h5, h3, h4] at h2
    exact h2
  refine ⟨WithLp.ofLp v, ⟨hHp, ?_, ?_⟩, ?_⟩
  · have := hv1
    rw [conjugate_eq_Hstar' hp hx p] at this
    have h2 := EReal.coe_eq_coe_iff.mp this
    rw [h2]
    change inner ℝ (toE p) v - H x (WithLp.ofLp v) = _
    rw [show inner ℝ (toE p) v = (WithLp.ofLp v) ⬝ p from inner_toE p (WithLp.ofLp v)]
  · have key : Hstar H x = (fun p' : EuclideanSpace ℝ (Fin N) =>
        (conjugate (fun v => ((HE H x v : ℝ) : EReal)) (innerSL ℝ p')).toReal) ∘ toECLM N := by
      funext p'
      simp only [Function.comp_apply, toECLM_apply]
      rw [conjugate_eq_Hstar' hp hx p', EReal.toReal_coe]
    rw [key]
    have h := hv3.comp p (toECLM N).hasFDerivAt
    have e : dotFunctional (WithLp.ofLp v) = (innerSL ℝ v).comp (toECLM N) := by
      ext w
      simp only [ContinuousLinearMap.comp_apply, toECLM_apply, innerSL_apply_apply,
        dotFunctional_apply]
      have : v = toE (WithLp.ofLp v) := rfl
      rw [this, inner_toE]
      exact dotProduct_comm _ _
    rw [e]
    exact h
  · rintro y' ⟨hy1, -, -⟩
    exact Hp_injective hp hx (hy1.trans hHp.symm)

end GomesRicciardiChallenge
