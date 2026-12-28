/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJLocalSpace
import PDEBase.Parabolic.ViscousHJRegularityDuhamel

/-!
# The Duhamel map of the linearized equation, on the space of jets of the correction

Second file of the packet `TRAN-VISCOUS-HJ-REGULARITY` (plan in `ViscousHJRegularity.lean`).

We study the linear equation `w_t + λ w + b(x, t) · Dw + c(x, t) = ε Δw` through its mild form
`w = σ + ∫₀ᵗ S(t - s) F[w](s) ds` with `F[w] = -(λ w + b · Dw + c)` and `σ` a given function (in
the application the heat semigroup applied to the datum).  The datum is only `C¹`, so
`D²σ(t) = O(t^{-1/2})`, and `D²w` is not bounded near `t = 0`.  The correction `v = w - σ`, however,
has `D² v` bounded (the Duhamel integral of a forcing with `‖D_x F‖ ≲ s^{-1/2}` gains the singular
factor back: `ViscousHJRegularityDuhamel.lean`).  So the unknown is the jet `(v, Dv, D²v)`, an
element of a complete space of bounded continuous functions on `ℝⁿ × (0, τ]`, and the map

`X = (v, P, Q) ↦ (D[F[σ + v]], D(D[F[σ + v]]), D²(D[F[σ + v]]))`, `D[f](x, t) = ∫₀ᵗ S(t - s) f ds`,

is a contraction for small `τ`, with constant `max (τ, 4 c₁ √(τ/ε)) · (|λ| + B₀ + B₁)`.

## Main declarations

* `LinTriple n τ`, `Consistent`: the space of jets, and the closed subset where `P = Dv`, `Q = DP`.
* `LinHyp`: the hypotheses (coefficients `b, c` and the free solution `σ`).
* `linMap`: the map on the subtype of consistent triples; `linMap_lipschitz` is the contraction.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators BoundedContinuousFunction

noncomputable section

namespace PDEBase.Parabolic

/-! ### The domain `ℝⁿ × (0, τ]` and extension in time -/

/-- The domain `ℝⁿ × (0, τ]`. -/
abbrev TDom (n : ℕ) (τ : ℝ) : Type := Eucl n × Ioc (0 : ℝ) τ

/-- The space of jets `(v, P, Q)`, bounded and continuous on `ℝⁿ × (0, τ]`. -/
abbrev LinTriple (n : ℕ) (τ : ℝ) : Type :=
  (TDom n τ →ᵇ ℝ) × (TDom n τ →ᵇ (Eucl n →L[ℝ] ℝ)) ×
    (TDom n τ →ᵇ (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)))

instance completeSpace_linTriple (n : ℕ) (τ : ℝ) : CompleteSpace (LinTriple n τ) := by
  have h1 : CompleteSpace (TDom n τ →ᵇ ℝ) := inferInstance
  have h2 : CompleteSpace (TDom n τ →ᵇ (Eucl n →L[ℝ] ℝ)) := inferInstance
  have h3 : CompleteSpace (TDom n τ →ᵇ (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ))) := inferInstance
  have h4 : CompleteSpace ((TDom n τ →ᵇ (Eucl n →L[ℝ] ℝ)) ×
      (TDom n τ →ᵇ (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)))) := inferInstance
  exact inferInstance

section Ext

variable {n : ℕ} {τ : ℝ}

/-- The extension of a function on `ℝⁿ × (0, τ]` to `ℝⁿ × ℝ`: constant in time after `τ`, and zero
for `t ≤ 0` (where it is never used). -/
def extT {V : Type*} [Zero V] (hτ : 0 < τ) (F : TDom n τ → V) (p : Eucl n × ℝ) : V :=
  if h : 0 < p.2 then F (p.1, ⟨min p.2 τ, lt_min h hτ, min_le_right _ _⟩) else 0

theorem extT_pos {V : Type*} [Zero V] (hτ : 0 < τ) (F : TDom n τ → V) (x : Eucl n) {s : ℝ}
    (hs : 0 < s) :
    extT hτ F (x, s) = F (x, ⟨min s τ, lt_min hs hτ, min_le_right _ _⟩) := by
  simp [extT, hs]

theorem extT_of_mem {V : Type*} [Zero V] (hτ : 0 < τ) (F : TDom n τ → V) (x : Eucl n) {t : ℝ}
    (ht : t ∈ Ioc 0 τ) : extT hτ F (x, t) = F (x, ⟨t, ht⟩) := by
  rw [extT_pos hτ F x ht.1]
  congr 2
  exact Subtype.ext (min_eq_left ht.2)

theorem continuousOn_extT {V : Type*} [Zero V] [TopologicalSpace V] (hτ : 0 < τ)
    {F : TDom n τ → V} (hF : Continuous F) : ContinuousOn (extT hτ F) (univ ×ˢ Ioi 0) := by
  rw [continuousOn_iff_continuous_restrict]
  let ψ : ↥((univ : Set (Eucl n)) ×ˢ Ioi (0 : ℝ)) → TDom n τ := fun q =>
    (q.1.1, ⟨min q.1.2 τ, lt_min q.2.2 hτ, min_le_right _ _⟩)
  have hψ : Continuous ψ := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
    refine Continuous.subtype_mk ?_ _
    exact (continuous_snd.comp continuous_subtype_val).min continuous_const
  refine (hF.comp hψ).congr (fun q => ?_)
  obtain ⟨⟨x, s⟩, hq⟩ := q
  exact (extT_pos hτ F x hq.2).symm

theorem norm_extT_le {V : Type*} [NormedAddCommGroup V] (hτ : 0 < τ) (F : TDom n τ →ᵇ V)
    (p : Eucl n × ℝ) : ‖extT hτ (⇑F) p‖ ≤ ‖F‖ := by
  unfold extT
  split_ifs
  · exact F.norm_coe_le_norm _
  · simp

theorem extT_sub {V : Type*} [NormedAddCommGroup V] (hτ : 0 < τ) (F G : TDom n τ →ᵇ V)
    (p : Eucl n × ℝ) : extT hτ (⇑F) p - extT hτ (⇑G) p = extT hτ (⇑(F - G)) p := by
  unfold extT
  split_ifs <;> simp

end Ext

/-! ### Consistent triples -/

section Consistent

variable {n : ℕ} {τ : ℝ}

/-- The triple is the jet of a function: `P = Dv` and `Q = DP` on every time slice. -/
structure Consistent (X : LinTriple n τ) : Prop where
  hasP : ∀ (x : Eucl n) (t : Ioc (0 : ℝ) τ), HasFDerivAt (fun y => X.1 (y, t)) (X.2.1 (x, t)) x
  hasQ : ∀ (x : Eucl n) (t : Ioc (0 : ℝ) τ), HasFDerivAt (fun y => X.2.1 (y, t)) (X.2.2 (x, t)) x

theorem isClosed_consistent : IsClosed {X : LinTriple n τ | Consistent X} := by
  refine isSeqClosed_iff_isClosed.mp fun seq s hseq hlim => ?_
  have hs : ∀ k, Consistent (seq k) := hseq
  have hu : Tendsto (fun k => (seq k).1) atTop (𝓝 s.1) := (continuous_fst.tendsto s).comp hlim
  have hP : Tendsto (fun k => (seq k).2.1) atTop (𝓝 s.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto s).comp hlim
  have hQ : Tendsto (fun k => (seq k).2.2) atTop (𝓝 s.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto s).comp hlim
  have hu' := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hu
  have hP' := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hP
  have hQ' := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hQ
  show Consistent s
  refine { hasP := fun x t => ?_, hasQ := fun x t => ?_ }
  · exact hasFDerivAt_of_tendstoUniformly (l := atTop)
      (f := fun k y => (seq k).1 (y, t)) (f' := fun k y => (seq k).2.1 (y, t))
      (g := fun y => s.1 (y, t)) (g' := fun y => s.2.1 (y, t))
      (hP'.comp (fun y : Eucl n => (y, t))) (fun k y => (hs k).hasP y t)
      (fun y => hu'.tendsto_at (y, t)) x
  · exact hasFDerivAt_of_tendstoUniformly (l := atTop)
      (f := fun k y => (seq k).2.1 (y, t)) (f' := fun k y => (seq k).2.2 (y, t))
      (g := fun y => s.2.1 (y, t)) (g' := fun y => s.2.2 (y, t))
      (hQ'.comp (fun y : Eucl n => (y, t))) (fun k y => (hs k).hasQ y t)
      (fun y => hP'.tendsto_at (y, t)) x

theorem consistent_zero : Consistent (0 : LinTriple n τ) where
  hasP := fun x t => by simpa using hasFDerivAt_const (0 : ℝ) x
  hasQ := fun x t => by simpa using hasFDerivAt_const (0 : Eucl n →L[ℝ] ℝ) x

end Consistent

/-! ### The forcing of the linearized equation -/

section Forcing

variable {n : ℕ}

/-- `D_x b (y, s)`. -/
def Db (b : Eucl n × ℝ → Eucl n) (p : Eucl n × ℝ) : Eucl n →L[ℝ] Eucl n :=
  fderiv ℝ (fun y => b (y, p.2)) p.1

/-- `D_x c (y, s)`. -/
def Dc (c : Eucl n × ℝ → ℝ) (p : Eucl n × ℝ) : Eucl n →L[ℝ] ℝ :=
  fderiv ℝ (fun y => c (y, p.2)) p.1

/-- The forcing `-(λ w + b · Dw + c)` of `w_t - ε Δw = ·`, in terms of `w` and `P = Dw`. -/
def linForce (lam : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ) (W : Eucl n × ℝ → ℝ)
    (P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)) : Eucl n × ℝ → ℝ :=
  fun p => -(lam * W p + P p (b p) + c p)

/-- The `x`-derivative of the forcing, in terms of `P = Dw` and `Q = DP`. -/
def linForceGrad (lam : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ)
    (P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ))
    (Q : Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ))) : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ) :=
  fun p => -(lam • P p + ((P p).comp (Db b p) + (Q p).flip (b p)) + Dc c p)

theorem linForceGrad_apply (lam : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ)
    (P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)) (Q : Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)))
    (p : Eucl n × ℝ) (e : Eucl n) :
    linForceGrad lam b c P Q p e =
      -(lam * P p e + (P p (Db b p e) + Q p e (b p)) + Dc c p e) := by
  simp [linForceGrad]

theorem hasFDerivAt_linForce {lam : ℝ} {b : Eucl n × ℝ → Eucl n} {c : Eucl n × ℝ → ℝ}
    {W : Eucl n × ℝ → ℝ} {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)}
    {Q : Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ))} {x : Eucl n} {s : ℝ}
    (hW : HasFDerivAt (fun y => W (y, s)) (P (x, s)) x)
    (hP : HasFDerivAt (fun y => P (y, s)) (Q (x, s)) x)
    (hb : HasFDerivAt (fun y => b (y, s)) (Db b (x, s)) x)
    (hc : HasFDerivAt (fun y => c (y, s)) (Dc c (x, s)) x) :
    HasFDerivAt (fun y => linForce lam b c W P (y, s)) (linForceGrad lam b c P Q (x, s)) x := by
  have := (((hW.const_mul lam).add (hP.clm_apply hb)).add hc).neg
  exact this

theorem norm_linForceGrad_le {lam B0 B1 C1 R1 R2 : ℝ} {b : Eucl n × ℝ → Eucl n}
    {c : Eucl n × ℝ → ℝ} {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)}
    {Q : Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ))} {p : Eucl n × ℝ}
    (hb : ‖b p‖ ≤ B0) (hDb : ‖Db b p‖ ≤ B1) (hDc : ‖Dc c p‖ ≤ C1) (hP : ‖P p‖ ≤ R1)
    (hQ : ‖Q p‖ ≤ R2) :
    ‖linForceGrad lam b c P Q p‖ ≤ (|lam| + B1) * R1 + B0 * R2 + C1 := by
  have hB0 : 0 ≤ B0 := (norm_nonneg _).trans hb
  have hR1 : 0 ≤ R1 := (norm_nonneg _).trans hP
  have hR2 : 0 ≤ R2 := (norm_nonneg _).trans hQ
  have hB1 : 0 ≤ B1 := (norm_nonneg _).trans hDb
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans hDc
  have hK : 0 ≤ (|lam| + B1) * R1 + B0 * R2 + C1 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun e => ?_
  rw [linForceGrad_apply, norm_neg]
  have h1 : ‖P p e‖ ≤ R1 * ‖e‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  have h2 : ‖P p (Db b p e)‖ ≤ R1 * (B1 * ‖e‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hP
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hDb (norm_nonneg _))) (norm_nonneg _) hR1)
  have h3 : ‖Q p e (b p)‖ ≤ R2 * ‖e‖ * B0 := by
    calc ‖Q p e (b p)‖ ≤ ‖Q p e‖ * ‖b p‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖Q p‖ * ‖e‖) * B0 := mul_le_mul (ContinuousLinearMap.le_opNorm _ _) hb (norm_nonneg _)
          (by positivity)
      _ ≤ R2 * ‖e‖ * B0 := by gcongr
  have h4 : ‖Dc c p e‖ ≤ C1 * ‖e‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hDc (norm_nonneg _))
  have h0 : ‖lam * P p e‖ ≤ |lam| * (R1 * ‖e‖) := by
    rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have t1 := norm_add_le (lam * P p e + (P p (Db b p e) + Q p e (b p))) (Dc c p e)
  have t2 := norm_add_le (lam * P p e) (P p (Db b p e) + Q p e (b p))
  have t3 := norm_add_le (P p (Db b p e)) (Q p e (b p))
  nlinarith [t1, t2, t3, h0, h2, h3, h4]

end Forcing

/-! ### The hypotheses -/

section Hyp

variable {n : ℕ}

/-- The hypotheses of the linear theory: coefficients `b, c` on `s > 0` (bounded, `C¹` in `x` with
bounded continuous derivative, continuous), and a free solution `σ` (`C²` in `x` for `t > 0`, with
`D²σ = O(t^{-1/2})`).  All the bounds are uniform in `x`. -/
structure LinHyp (ε : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ) (σ : Eucl n × ℝ → ℝ)
    (A0 A1 A2 B0 B1 C0 C1 : ℝ) : Prop where
  eps_pos : 0 < ε
  A0_nonneg : 0 ≤ A0
  A1_nonneg : 0 ≤ A1
  A2_nonneg : 0 ≤ A2
  B0_nonneg : 0 ≤ B0
  B1_nonneg : 0 ≤ B1
  C0_nonneg : 0 ≤ C0
  C1_nonneg : 0 ≤ C1
  b_cont : ContinuousOn b (univ ×ˢ Ioi 0)
  b_smooth : ∀ s, 0 < s → ContDiff ℝ 1 (fun y => b (y, s))
  b_dcont : ContinuousOn (fun p : Eucl n × ℝ => Db b p) (univ ×ˢ Ioi 0)
  b_bound : ∀ y s, 0 < s → ‖b (y, s)‖ ≤ B0
  b_dbound : ∀ y s, 0 < s → ‖Db b (y, s)‖ ≤ B1
  c_cont : ContinuousOn c (univ ×ˢ Ioi 0)
  c_smooth : ∀ s, 0 < s → ContDiff ℝ 1 (fun y => c (y, s))
  c_dcont : ContinuousOn (fun p : Eucl n × ℝ => Dc c p) (univ ×ˢ Ioi 0)
  c_bound : ∀ y s, 0 < s → ‖c (y, s)‖ ≤ C0
  c_dbound : ∀ y s, 0 < s → ‖Dc c (y, s)‖ ≤ C1
  σ_smooth : ∀ t, 0 < t → ContDiff ℝ 2 (fun y => σ (y, t))
  σ_cont0 : ContinuousOn σ (univ ×ˢ Ioi 0)
  σ_cont1 : ContinuousOn (fun p : Eucl n × ℝ => dx1 σ p.1 p.2) (univ ×ˢ Ioi 0)
  σ_cont2 : ContinuousOn (fun p : Eucl n × ℝ => dx2 σ p.1 p.2) (univ ×ˢ Ioi 0)
  σ_bound0 : ∀ y t, 0 < t → ‖σ (y, t)‖ ≤ A0
  σ_bound1 : ∀ y t, 0 < t → ‖dx1 σ y t‖ ≤ A1
  σ_bound2 : ∀ y t, 0 < t → ‖dx2 σ y t‖ ≤ A2 * t ^ (-(1 / 2 : ℝ))

variable {ε : ℝ} (lam : ℝ) {b : Eucl n × ℝ → Eucl n} {c : Eucl n × ℝ → ℝ} {σ : Eucl n × ℝ → ℝ}
  {A0 A1 A2 B0 B1 C0 C1 : ℝ} {τ : ℝ}

/-- The values of `σ + v`. -/
def jetW (σ : Eucl n × ℝ → ℝ) (hτ : 0 < τ) (X : LinTriple n τ) : Eucl n × ℝ → ℝ :=
  fun p => σ p + extT hτ ⇑X.1 p

/-- The values of `D(σ + v)`. -/
def jetP (σ : Eucl n × ℝ → ℝ) (hτ : 0 < τ) (X : LinTriple n τ) :
    Eucl n × ℝ → (Eucl n →L[ℝ] ℝ) :=
  fun p => dx1 σ p.1 p.2 + extT hτ ⇑X.2.1 p

/-- The values of `D²(σ + v)`. -/
def jetQ (σ : Eucl n × ℝ → ℝ) (hτ : 0 < τ) (X : LinTriple n τ) :
    Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)) :=
  fun p => dx2 σ p.1 p.2 + extT hτ ⇑X.2.2 p

/-- The forcing `-(λ w + b · Dw + c)` evaluated on `w = σ + v`. -/
def gOf (lam : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ) (σ : Eucl n × ℝ → ℝ)
    (hτ : 0 < τ) (X : LinTriple n τ) : Eucl n × ℝ → ℝ :=
  linForce lam b c (jetW σ hτ X) (jetP σ hτ X)

/-- Its `x`-derivative. -/
def gGrad (lam : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ) (σ : Eucl n × ℝ → ℝ)
    (hτ : 0 < τ) (X : LinTriple n τ) : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ) :=
  linForceGrad lam b c (jetP σ hτ X) (jetQ σ hτ X)

theorem hasFDerivAt_jet (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X : LinTriple n τ} (hX : Consistent X) (x : Eucl n) {s : ℝ} (hs : 0 < s) :
    HasFDerivAt (fun y => jetW σ hτ X (y, s)) (jetP σ hτ X (x, s)) x ∧
      HasFDerivAt (fun y => jetP σ hτ X (y, s)) (jetQ σ hτ X (x, s)) x := by
  have hσ2 := hH.σ_smooth s hs
  have h1 : HasFDerivAt (fun y => σ (y, s)) (dx1 σ x s) x :=
    ((hσ2.differentiable (by norm_num)) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => dx1 σ y s) (dx2 σ x s) x :=
    (((hσ2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt
  set t' : Ioc (0 : ℝ) τ := ⟨min s τ, lt_min hs hτ, min_le_right _ _⟩
  have e1 : (fun y => extT hτ ⇑X.1 (y, s)) = fun y => X.1 (y, t') :=
    funext fun y => extT_pos hτ _ y hs
  have e2 : (fun y => extT hτ ⇑X.2.1 (y, s)) = fun y => X.2.1 (y, t') :=
    funext fun y => extT_pos hτ _ y hs
  have h3 : HasFDerivAt (fun y => extT hτ ⇑X.1 (y, s)) (extT hτ ⇑X.2.1 (x, s)) x := by
    rw [e1, extT_pos hτ _ x hs]; exact hX.hasP x t'
  have h4 : HasFDerivAt (fun y => extT hτ ⇑X.2.1 (y, s)) (extT hτ ⇑X.2.2 (x, s)) x := by
    rw [e2, extT_pos hτ _ x hs]; exact hX.hasQ x t'
  exact ⟨h1.add h3, h2.add h4⟩

theorem hasFDerivAt_gOf (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X : LinTriple n τ} (hX : Consistent X) (x : Eucl n) {s : ℝ} (hs : 0 < s) :
    HasFDerivAt (fun y => gOf lam b c σ hτ X (y, s)) (gGrad lam b c σ hτ X (x, s)) x := by
  obtain ⟨h1, h2⟩ := hasFDerivAt_jet hH hτ hX x hs
  exact hasFDerivAt_linForce (lam := lam) h1 h2
    (((hH.b_smooth s hs).differentiable (by norm_num)) x).hasFDerivAt
    (((hH.c_smooth s hs).differentiable (by norm_num)) x).hasFDerivAt

theorem continuousOn_jetW (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (X : LinTriple n τ) : ContinuousOn (jetW σ hτ X) (univ ×ˢ Ioi 0) :=
  hH.σ_cont0.add (continuousOn_extT hτ X.1.continuous)

theorem continuousOn_jetP (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (X : LinTriple n τ) : ContinuousOn (jetP σ hτ X) (univ ×ˢ Ioi 0) :=
  hH.σ_cont1.add (continuousOn_extT hτ X.2.1.continuous)

theorem continuousOn_jetQ (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (X : LinTriple n τ) : ContinuousOn (jetQ σ hτ X) (univ ×ˢ Ioi 0) :=
  hH.σ_cont2.add (continuousOn_extT hτ X.2.2.continuous)

theorem continuousOn_gOf (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (X : LinTriple n τ) : ContinuousOn (gOf lam b c σ hτ X) (univ ×ˢ Ioi 0) := by
  have := (((continuousOn_const (c := lam)).mul (continuousOn_jetW hH hτ X)).add
    ((continuousOn_jetP hH hτ X).clm_apply hH.b_cont)).add hH.c_cont
  exact this.neg

theorem continuousOn_gGrad (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (X : LinTriple n τ) : ContinuousOn (gGrad lam b c σ hτ X) (univ ×ˢ Ioi 0) := by
  refine continuousOn_clm_apply.mpr fun e => ?_
  have hP := continuousOn_jetP hH hτ X
  have hQ := continuousOn_jetQ hH hτ X
  have hform : ∀ p : Eucl n × ℝ, gGrad lam b c σ hτ X p e =
      -(lam * jetP σ hτ X p e + (jetP σ hτ X p (Db b p e) + jetQ σ hτ X p e (b p)) +
        Dc c p e) := fun p => linForceGrad_apply lam b c _ _ p e
  simp only [hform]
  refine ContinuousOn.neg (((continuousOn_const.mul (hP.clm_apply continuousOn_const)).add
    ((hP.clm_apply (hH.b_dcont.clm_apply continuousOn_const)).add
      ((hQ.clm_apply continuousOn_const).clm_apply hH.b_cont))).add
    (hH.c_dcont.clm_apply continuousOn_const))

theorem norm_jet_bounds (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (X : LinTriple n τ) {N : ℝ} (hN : ‖X‖ ≤ N) (y : Eucl n) {s : ℝ} (hs : 0 < s) :
    ‖jetW σ hτ X (y, s)‖ ≤ A0 + N ∧ ‖jetP σ hτ X (y, s)‖ ≤ A1 + N ∧
      ‖jetQ σ hτ X (y, s)‖ ≤ A2 * s ^ (-(1 / 2 : ℝ)) + N := by
  have h1 : ‖X.1‖ ≤ N := (norm_fst_le X).trans hN
  have h2 : ‖X.2.1‖ ≤ N := ((norm_fst_le X.2).trans (norm_snd_le X)).trans hN
  have h3 : ‖X.2.2‖ ≤ N := ((norm_snd_le X.2).trans (norm_snd_le X)).trans hN
  refine ⟨?_, ?_, ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (hH.σ_bound0 y s hs)
      ((norm_extT_le hτ X.1 (y, s)).trans h1))
  · exact (norm_add_le _ _).trans (add_le_add (hH.σ_bound1 y s hs)
      ((norm_extT_le hτ X.2.1 (y, s)).trans h2))
  · exact (norm_add_le _ _).trans (add_le_add (hH.σ_bound2 y s hs)
      ((norm_extT_le hτ X.2.2 (y, s)).trans h3))

/-- The forcing `gOf X` is a singular forcing with a singular derivative, for `X` consistent. -/
theorem isSingularC1_gOf (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X : LinTriple n τ} (hX : Consistent X) {N : ℝ} (hN : ‖X‖ ≤ N) :
    IsSingularC1Forcing (gOf lam b c σ hτ X) (|lam| * (A0 + N) + B0 * (A1 + N) + C0) 0
      ((|lam| + B1) * (A1 + N) + B0 * N + C1) (B0 * A2) := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hA0 := hH.A0_nonneg
  have hA1 := hH.A1_nonneg
  have hA2 := hH.A2_nonneg
  have hB0 := hH.B0_nonneg
  have hB1 := hH.B1_nonneg
  have hC0 := hH.C0_nonneg
  have hC1 := hH.C1_nonneg
  refine
    { sing :=
        { a_nonneg := by positivity
          b_nonneg := le_rfl
          cont := continuousOn_gOf lam hH hτ X
          bound := fun y s hs => ?_ }
      a'_nonneg := by positivity
      b'_nonneg := by positivity
      smooth := fun s hs => ?_
      dcont := ?_
      dbound := fun y s hs => ?_ }
  · obtain ⟨h1, h2, -⟩ := norm_jet_bounds hH hτ X hN y hs
    have hb := hH.b_bound y s hs
    have hc := hH.c_bound y s hs
    show ‖-(lam * jetW σ hτ X (y, s) + jetP σ hτ X (y, s) (b (y, s)) + c (y, s))‖ ≤
      singBound _ 0 s
    rw [norm_neg, singBound, zero_mul, add_zero]
    have e1 : ‖lam * jetW σ hτ X (y, s)‖ ≤ |lam| * (A0 + N) := by
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have e2 : ‖jetP σ hτ X (y, s) (b (y, s))‖ ≤ B0 * (A1 + N) := by
      calc _ ≤ ‖jetP σ hτ X (y, s)‖ * ‖b (y, s)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (A1 + N) * B0 := mul_le_mul h2 hb (norm_nonneg _) (by positivity)
        _ = _ := by ring
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2)) hc)).trans
      (le_of_eq (by ring))
  · have hfd : fderiv ℝ (fun y => gOf lam b c σ hτ X (y, s)) =
        fun y => gGrad lam b c σ hτ X (y, s) :=
      funext fun y => (hasFDerivAt_gOf lam hH hτ hX y hs).fderiv
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun y => (hasFDerivAt_gOf lam hH hτ hX y hs).differentiableAt, ?_⟩
    rw [hfd]
    exact (continuousOn_gGrad lam hH hτ X).comp_continuous
      (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hs⟩)
  · refine (continuousOn_gGrad lam hH hτ X).congr (fun p hp => ?_)
    exact (hasFDerivAt_gOf lam hH hτ hX p.1 hp.2).fderiv
  · obtain ⟨-, h2, h3⟩ := norm_jet_bounds hH hτ X hN y hs
    rw [(hasFDerivAt_gOf lam hH hτ hX y hs).fderiv]
    have := norm_linForceGrad_le (lam := lam) (b := b) (c := c) (p := (y, s))
      (hH.b_bound y s hs) (hH.b_dbound y s hs) (hH.c_dbound y s hs) h2 h3
    refine this.trans (le_of_eq ?_)
    unfold singBound
    ring


end Hyp

/-! ### The image triple -/

section Map

variable {n : ℕ} {τ : ℝ}

/-- The Duhamel image `∫₀ᵗ S(t - s) (-(λ w + b · Dw + c))[w = σ + v] ds`, as a function on
`ℝⁿ × ℝ`. -/
def imgV (ε lam : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ) (σ : Eucl n × ℝ → ℝ)
    (hτ : 0 < τ) (X : LinTriple n τ) : Eucl n × ℝ → ℝ :=
  fun p => heatDuhamelBounded ε (gOf lam b c σ hτ X) p.1 p.2

/-- A point of `ℝⁿ × (0, τ]` as a point of `ℝⁿ × ℝ`. -/
def coeT (q : TDom n τ) : Eucl n × ℝ := (q.1, (q.2 : ℝ))

theorem continuous_coeT : Continuous (coeT : TDom n τ → Eucl n × ℝ) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem coeT_pos (q : TDom n τ) : 0 < (coeT q).2 := q.2.2.1

variable {ε : ℝ} (lam : ℝ) {b : Eucl n × ℝ → Eucl n} {c : Eucl n × ℝ → ℝ} {σ : Eucl n × ℝ → ℝ}
  {A0 A1 A2 B0 B1 C0 C1 : ℝ}

theorem imgV_dx1 (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ) {X : LinTriple n τ}
    (hX : Consistent X) (x : Eucl n) {t : ℝ} (ht : 0 < t) :
    dx1 (imgV ε lam b c σ hτ X) x t = heatDuhamelBoundedGrad ε (gOf lam b c σ hτ X) x t :=
  (hasFDerivAt_heatDuhamel_sing hH.eps_pos (isSingularC1_gOf lam hH hτ hX (le_refl ‖X‖)).sing
    x ht).fderiv

theorem imgV_contDiff (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X : LinTriple n τ} (hX : Consistent X) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (fun y => imgV ε lam b c σ hτ X (y, t)) :=
  contDiff_two_heatDuhamel_sing hH.eps_pos (isSingularC1_gOf lam hH hτ hX (le_refl ‖X‖)) ht

theorem imgV_dx2_apply (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X : LinTriple n τ} (hX : Consistent X) (x : Eucl n) {t : ℝ} (ht : 0 < t) (e e' : Eucl n) :
    dx2 (imgV ε lam b c σ hτ X) x t e' e =
      heatDuhamelBoundedGrad ε (dirDeriv (gOf lam b c σ hτ X) e) x t e' :=
  fderiv_fderiv_heatDuhamel_sing_apply hH.eps_pos
    (isSingularC1_gOf lam hH hτ hX (le_refl ‖X‖)) x ht e e'

theorem continuous_rawV (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X : LinTriple n τ} (hX : Consistent X) :
    Continuous (fun q : TDom n τ => imgV ε lam b c σ hτ X (coeT q)) := by
  rw [continuous_iff_continuousAt]
  intro q
  have h := continuousAt_heatDuhamel_sing hH.eps_pos
    (isSingularC1_gOf lam hH hτ hX (le_refl ‖X‖)).sing (p₀ := coeT q) (coeT_pos q)
  exact h.comp (f := fun q : TDom n τ => coeT q) continuous_coeT.continuousAt

theorem continuous_rawP (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X : LinTriple n τ} (hX : Consistent X) :
    Continuous (fun q : TDom n τ => dx1 (imgV ε lam b c σ hτ X) q.1 q.2) := by
  have hfun : (fun q : TDom n τ => dx1 (imgV ε lam b c σ hτ X) q.1 q.2) =
      fun q => heatDuhamelBoundedGrad ε (gOf lam b c σ hτ X) (coeT q).1 (coeT q).2 :=
    funext fun q => imgV_dx1 lam hH hτ hX q.1 q.2.2.1
  rw [hfun, continuous_iff_continuousAt]
  intro q
  have h := continuousAt_heatDuhamelBoundedGrad_sing hH.eps_pos
    (isSingularC1_gOf lam hH hτ hX (le_refl ‖X‖)).sing (p₀ := coeT q) (coeT_pos q)
  exact h.comp (f := fun q : TDom n τ => coeT q) continuous_coeT.continuousAt

theorem continuous_rawQ (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X : LinTriple n τ} (hX : Consistent X) :
    Continuous (fun q : TDom n τ => dx2 (imgV ε lam b c σ hτ X) q.1 q.2) := by
  refine continuous_clm_apply.mpr fun e' => continuous_clm_apply.mpr fun e => ?_
  have hfun : (fun q : TDom n τ => dx2 (imgV ε lam b c σ hτ X) q.1 q.2 e' e) =
      fun q => heatDuhamelBoundedGrad ε (dirDeriv (gOf lam b c σ hτ X) e) (coeT q).1 (coeT q).2
        e' :=
    funext fun q => imgV_dx2_apply lam hH hτ hX q.1 q.2.2.1 e e'
  rw [hfun, continuous_iff_continuousAt]
  intro q
  have h := continuousAt_heatDuhamelBoundedGrad_sing hH.eps_pos
    ((isSingularC1_gOf lam hH hτ hX (le_refl ‖X‖)).dir e) (p₀ := coeT q) (coeT_pos q)
  have h2 := h.comp (f := fun q : TDom n τ => coeT q) continuous_coeT.continuousAt
  exact h2.clm_apply continuousAt_const

/-- Constant of the bound for the forcing: `|λ|(A₀ + N) + B₀ (A₁ + N) + C₀`. -/
def imgC0 (lam A0 A1 B0 C0 N : ℝ) : ℝ := |lam| * (A0 + N) + B0 * (A1 + N) + C0

/-- Constant of the bound for the derivative of the forcing: `(|λ| + B₁)(A₁ + N) + B₀ N + C₁`. -/
def imgC1 (lam A1 B0 B1 C1 N : ℝ) : ℝ := (|lam| + B1) * (A1 + N) + B0 * N + C1

theorem imgC0_nonneg (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ imgC0 lam A0 A1 B0 C0 N := by
  have := hH.A0_nonneg; have := hH.A1_nonneg; have := hH.B0_nonneg; have := hH.C0_nonneg
  unfold imgC0; positivity

theorem imgC1_nonneg (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ imgC1 lam A1 B0 B1 C1 N := by
  have := hH.A1_nonneg; have := hH.B0_nonneg; have := hH.B1_nonneg; have := hH.C1_nonneg
  unfold imgC1; positivity

theorem norm_rawV_le (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X : LinTriple n τ} (hX : Consistent X) (q : TDom n τ) :
    ‖imgV ε lam b c σ hτ X (coeT q)‖ ≤ imgC0 lam A0 A1 B0 C0 ‖X‖ * τ := by
  have hsing := isSingularC1_gOf lam hH hτ hX (le_refl ‖X‖)
  have h := norm_heatDuhamel_sing_le hH.eps_pos hsing.sing q.1 q.2.2.1.le
  have h0 := imgC0_nonneg lam hH (norm_nonneg X)
  show ‖heatDuhamelBounded ε (gOf lam b c σ hτ X) q.1 q.2‖ ≤ _
  refine h.trans ?_
  have e : imgC0 lam A0 A1 B0 C0 ‖X‖ * (q.2 : ℝ) + 2 * 0 * √(q.2 : ℝ) =
      imgC0 lam A0 A1 B0 C0 ‖X‖ * (q.2 : ℝ) := by ring
  have h' : |lam| * (A0 + ‖X‖) + B0 * (A1 + ‖X‖) + C0 = imgC0 lam A0 A1 B0 C0 ‖X‖ := rfl
  rw [h', e]
  exact mul_le_mul_of_nonneg_left q.2.2.2 h0

theorem norm_rawP_le (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X : LinTriple n τ} (hX : Consistent X) (q : TDom n τ) :
    ‖dx1 (imgV ε lam b c σ hτ X) q.1 q.2‖ ≤
      4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC0 lam A0 A1 B0 C0 ‖X‖) := by
  have hsing := isSingularC1_gOf lam hH hτ hX (le_refl ‖X‖)
  rw [imgV_dx1 lam hH hτ hX q.1 q.2.2.1]
  have h := norm_heatDuhamelBoundedGrad_sing_le hH.eps_pos hsing.sing q.1 q.2.2.1
  have h0 := imgC0_nonneg lam hH (norm_nonneg X)
  refine h.trans ?_
  have h' : |lam| * (A0 + ‖X‖) + B0 * (A1 + ‖X‖) + C0 = imgC0 lam A0 A1 B0 C0 ‖X‖ := rfl
  rw [h']
  have hs : √((q.2 : ℝ) / ε) ≤ √(τ / ε) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right q.2.2.2 hH.eps_pos.le)
  have : 4 * 2 ^ ((n : ℝ) / 2) * (√((q.2 : ℝ) / ε) * imgC0 lam A0 A1 B0 C0 ‖X‖ + 2 * 0 *
      ε ^ (-(1 / 2 : ℝ))) ≤ 4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC0 lam A0 A1 B0 C0 ‖X‖) := by
    have : 0 ≤ 4 * (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
    rw [mul_zero, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs h0) this
  simpa using this

theorem norm_rawQ_le (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X : LinTriple n τ} (hX : Consistent X) (q : TDom n τ) :
    ‖dx2 (imgV ε lam b c σ hτ X) q.1 q.2‖ ≤
      4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC1 lam A1 B0 B1 C1 ‖X‖ +
        2 * (B0 * A2) * ε ^ (-(1 / 2 : ℝ))) := by
  have hsing := isSingularC1_gOf lam hH hτ hX (le_refl ‖X‖)
  have h := norm_fderiv_fderiv_heatDuhamel_sing_le hH.eps_pos hsing q.1 q.2.2.1
  have h1 := imgC1_nonneg lam hH (norm_nonneg X)
  refine h.trans ?_
  have hs : √((q.2 : ℝ) / ε) ≤ √(τ / ε) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right q.2.2.2 hH.eps_pos.le)
  have h' : (|lam| + B1) * (A1 + ‖X‖) + B0 * ‖X‖ + C1 = imgC1 lam A1 B0 B1 C1 ‖X‖ := rfl
  rw [h']
  have : 0 ≤ 4 * (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hs h1) le_rfl) this

/-- The image triple: the jets `(v', Dv', D²v')` of `v' = ∫₀ᵗ S(t - s) F[σ + v] ds`. -/
def linImg (ε lam : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ) (σ : Eucl n × ℝ → ℝ)
    {A0 A1 A2 B0 B1 C0 C1 : ℝ} (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (X : ↥{X : LinTriple n τ | Consistent X}) : LinTriple n τ :=
  (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun q : TDom n τ => imgV ε lam b c σ hτ X.1 (coeT q)) (continuous_rawV lam hH hτ X.2)
      _ (norm_rawV_le lam hH hτ X.2),
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun q : TDom n τ => dx1 (imgV ε lam b c σ hτ X.1) q.1 q.2) (continuous_rawP lam hH hτ X.2)
      _ (norm_rawP_le lam hH hτ X.2),
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun q : TDom n τ => dx2 (imgV ε lam b c σ hτ X.1) q.1 q.2) (continuous_rawQ lam hH hτ X.2)
      _ (norm_rawQ_le lam hH hτ X.2))

theorem consistent_linImg (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (X : ↥{X : LinTriple n τ | Consistent X}) : Consistent (linImg ε lam b c σ hH hτ X) := by
  refine
    { hasP := fun x t => ?_
      hasQ := fun x t => ?_ }
  · have hc := imgV_contDiff lam hH hτ X.2 t.2.1
    exact ((hc.differentiable (by norm_num)) x).hasFDerivAt
  · have hc := imgV_contDiff lam hH hτ X.2 t.2.1
    exact (((hc.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt

/-- The Duhamel map on consistent triples. -/
def linMap (ε lam : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ) (σ : Eucl n × ℝ → ℝ)
    {A0 A1 A2 B0 B1 C0 C1 : ℝ} (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (X : ↥{X : LinTriple n τ | Consistent X}) : ↥{X : LinTriple n τ | Consistent X} :=
  ⟨linImg ε lam b c σ hH hτ X, consistent_linImg lam hH hτ X⟩

/-! ### The contraction estimate -/

theorem norm_extT_sub_le (hτ : 0 < τ) {V : Type*} [NormedAddCommGroup V] (F G : TDom n τ →ᵇ V)
    (p : Eucl n × ℝ) : ‖extT hτ ⇑(F - G) p‖ ≤ ‖F - G‖ := norm_extT_le hτ (F - G) p

theorem gOf_sub (hτ : 0 < τ) (X Y : LinTriple n τ) (p : Eucl n × ℝ) :
    gOf lam b c σ hτ X p - gOf lam b c σ hτ Y p =
      -(lam * extT hτ ⇑(X.1 - Y.1) p + extT hτ ⇑(X.2.1 - Y.2.1) p (b p)) := by
  unfold gOf linForce jetW jetP
  rw [← extT_sub hτ X.1 Y.1 p, ← extT_sub hτ X.2.1 Y.2.1 p]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
  ring

theorem Dc_zero (p : Eucl n × ℝ) : Dc (fun _ : Eucl n × ℝ => (0 : ℝ)) p = 0 := by
  unfold Dc
  exact fderiv_const_apply 0

theorem gGrad_sub (hτ : 0 < τ) (X Y : LinTriple n τ) (p : Eucl n × ℝ) (e : Eucl n) :
    gGrad lam b c σ hτ X p e - gGrad lam b c σ hτ Y p e =
      linForceGrad lam b (fun _ => (0 : ℝ)) (extT hτ ⇑(X.2.1 - Y.2.1))
        (extT hτ ⇑(X.2.2 - Y.2.2)) p e := by
  unfold gGrad
  rw [linForceGrad_apply, linForceGrad_apply, linForceGrad_apply]
  unfold jetP jetQ
  rw [← extT_sub hτ X.2.1 Y.2.1 p, ← extT_sub hτ X.2.2 Y.2.2 p]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, Dc_zero,
    ContinuousLinearMap.zero_apply]
  ring

theorem isSingular_gOf_sub (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (X Y : LinTriple n τ) :
    IsSingularForcing (fun p => gOf lam b c σ hτ X p - gOf lam b c σ hτ Y p)
      ((|lam| + B0) * ‖X - Y‖) 0 where
  a_nonneg := by have := hH.B0_nonneg; positivity
  b_nonneg := le_rfl
  cont := (continuousOn_gOf lam hH hτ X).sub (continuousOn_gOf lam hH hτ Y)
  bound y s hs := by
    have hB0 := hH.B0_nonneg
    have hD : ‖X - Y‖ ≥ 0 := norm_nonneg _
    have h1 : ‖extT hτ ⇑(X.1 - Y.1) (y, s)‖ ≤ ‖X - Y‖ :=
      (norm_extT_sub_le hτ X.1 Y.1 _).trans (norm_fst_le (X - Y))
    have h2 : ‖extT hτ ⇑(X.2.1 - Y.2.1) (y, s)‖ ≤ ‖X - Y‖ :=
      (norm_extT_sub_le hτ X.2.1 Y.2.1 _).trans
        ((norm_fst_le (X - Y).2).trans (norm_snd_le (X - Y)))
    rw [gOf_sub lam hτ X Y (y, s), norm_neg, singBound, zero_mul, add_zero]
    have e1 : ‖lam * extT hτ ⇑(X.1 - Y.1) (y, s)‖ ≤ |lam| * ‖X - Y‖ := by
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have e2 : ‖extT hτ ⇑(X.2.1 - Y.2.1) (y, s) (b (y, s))‖ ≤ B0 * ‖X - Y‖ := by
      calc _ ≤ ‖extT hτ ⇑(X.2.1 - Y.2.1) (y, s)‖ * ‖b (y, s)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖X - Y‖ * B0 := mul_le_mul h2 (hH.b_bound y s hs) (norm_nonneg _) hD
        _ = _ := by ring
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ |lam| * ‖X - Y‖ + B0 * ‖X - Y‖ := add_le_add e1 e2
      _ = _ := by ring

theorem isSingular_dirDeriv_sub (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    {X Y : LinTriple n τ} (hX : Consistent X) (hY : Consistent Y) (e : Eucl n) :
    IsSingularForcing (fun p => dirDeriv (gOf lam b c σ hτ X) e p -
      dirDeriv (gOf lam b c σ hτ Y) e p) ((|lam| + B1 + B0) * ‖X - Y‖ * ‖e‖) 0 where
  a_nonneg := by have := hH.B0_nonneg; have := hH.B1_nonneg; positivity
  b_nonneg := le_rfl
  cont := ((isSingularC1_gOf lam hH hτ hX (le_refl ‖X‖)).dir e).cont.sub
    ((isSingularC1_gOf lam hH hτ hY (le_refl ‖Y‖)).dir e).cont
  bound y s hs := by
    have hB0 := hH.B0_nonneg
    have hB1 := hH.B1_nonneg
    have hD : 0 ≤ ‖X - Y‖ := norm_nonneg _
    have h1 : ‖extT hτ ⇑(X.2.1 - Y.2.1) (y, s)‖ ≤ ‖X - Y‖ :=
      (norm_extT_sub_le hτ X.2.1 Y.2.1 _).trans
        ((norm_fst_le (X - Y).2).trans (norm_snd_le (X - Y)))
    have h2 : ‖extT hτ ⇑(X.2.2 - Y.2.2) (y, s)‖ ≤ ‖X - Y‖ :=
      (norm_extT_sub_le hτ X.2.2 Y.2.2 _).trans
        ((norm_snd_le (X - Y).2).trans (norm_snd_le (X - Y)))
    have hdd : dirDeriv (gOf lam b c σ hτ X) e (y, s) - dirDeriv (gOf lam b c σ hτ Y) e (y, s) =
        linForceGrad lam b (fun _ => (0 : ℝ)) (extT hτ ⇑(X.2.1 - Y.2.1))
          (extT hτ ⇑(X.2.2 - Y.2.2)) (y, s) e := by
      rw [← gGrad_sub lam hτ X Y (y, s) e]
      show fderiv ℝ (fun z => gOf lam b c σ hτ X (z, s)) y e -
        fderiv ℝ (fun z => gOf lam b c σ hτ Y (z, s)) y e = _
      rw [(hasFDerivAt_gOf lam hH hτ hX y hs).fderiv, (hasFDerivAt_gOf lam hH hτ hY y hs).fderiv]
    have hlin := norm_linForceGrad_le (lam := lam) (b := b) (c := fun _ => (0 : ℝ))
      (P := extT hτ ⇑(X.2.1 - Y.2.1)) (Q := extT hτ ⇑(X.2.2 - Y.2.2)) (p := (y, s))
      (B0 := B0) (B1 := B1) (C1 := 0) (R1 := ‖X - Y‖) (R2 := ‖X - Y‖)
      (hH.b_bound y s hs) (by
        have := hH.b_dbound y s hs
        exact this) (by rw [Dc_zero]; simp) h1 h2
    show ‖dirDeriv (gOf lam b c σ hτ X) e (y, s) - dirDeriv (gOf lam b c σ hτ Y) e (y, s)‖ ≤
      singBound _ 0 s
    rw [hdd, singBound, zero_mul, add_zero]
    calc _ ≤ ‖linForceGrad lam b (fun _ => (0 : ℝ)) (extT hτ ⇑(X.2.1 - Y.2.1))
          (extT hτ ⇑(X.2.2 - Y.2.2)) (y, s)‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((|lam| + B1) * ‖X - Y‖ + B0 * ‖X - Y‖ + 0) * ‖e‖ :=
          mul_le_mul_of_nonneg_right hlin (norm_nonneg _)
      _ = _ := by ring

theorem linMap_dist_le (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (hs1 : τ * (|lam| + B0 + B1) ≤ 1 / 2)
    (hs2 : 4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * (|lam| + B0 + B1) ≤ 1 / 2)
    (X Y : ↥{X : LinTriple n τ | Consistent X}) :
    dist (linMap ε lam b c σ hH hτ X) (linMap ε lam b c σ hH hτ Y) ≤ (1 / 2) * dist X Y := by
  have hε := hH.eps_pos
  have hB0 := hH.B0_nonneg
  have hB1 := hH.B1_nonneg
  set D : ℝ := ‖X.1 - Y.1‖ with hDdef
  have hdist : dist X Y = D := by
    rw [Subtype.dist_eq, dist_eq_norm]
  have hD : 0 ≤ D := norm_nonneg _
  rw [hdist]
  have hΛ : 0 ≤ |lam| + B0 + B1 := by positivity
  have hc₁ : 0 ≤ 4 * (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  have hsq : 0 ≤ √(τ / ε) := Real.sqrt_nonneg _
  have hsqt : ∀ t : ℝ, t ≤ τ → √(t / ε) ≤ √(τ / ε) := fun t ht =>
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht hε.le)
  have hsX := isSingularC1_gOf lam hH hτ X.2 (le_refl ‖X.1‖)
  have hsY := isSingularC1_gOf lam hH hτ Y.2 (le_refl ‖Y.1‖)
  have hgs := isSingular_gOf_sub lam hH hτ X.1 Y.1
  have hK : 4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * ((|lam| + B0 + B1) * D) ≤ (1 / 2) * D := by
    have := mul_le_mul_of_nonneg_right hs2 hD
    nlinarith [this]
  rw [Subtype.dist_eq]
  show dist (linImg ε lam b c σ hH hτ X) (linImg ε lam b c σ hH hτ Y) ≤ _
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le ?_ (max_le ?_ ?_)
  · -- the function
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun q => ?_
    show dist (imgV ε lam b c σ hτ X.1 (coeT q)) (imgV ε lam b c σ hτ Y.1 (coeT q)) ≤ _
    rw [dist_eq_norm]
    have e1 : imgV ε lam b c σ hτ X.1 (coeT q) - imgV ε lam b c σ hτ Y.1 (coeT q) =
        heatDuhamelBounded ε (fun p => gOf lam b c σ hτ X.1 p - gOf lam b c σ hτ Y.1 p)
          q.1 q.2 :=
      (heatDuhamel_sub_sing hε hsX.sing hsY.sing q.1 q.2.2.1).symm
    rw [e1]
    refine (norm_heatDuhamel_sing_le hε hgs q.1 q.2.2.1.le).trans ?_
    have ht := q.2.2.2
    have : (|lam| + B0) * ‖X.1 - Y.1‖ * (q.2 : ℝ) + 2 * 0 * √(q.2 : ℝ) ≤
        (|lam| + B0 + B1) * D * τ := by
      have : (|lam| + B0) * ‖X.1 - Y.1‖ * (q.2 : ℝ) ≤ (|lam| + B0 + B1) * D * τ := by
        have h1 : (|lam| + B0) ≤ |lam| + B0 + B1 := by linarith
        calc (|lam| + B0) * ‖X.1 - Y.1‖ * (q.2 : ℝ) ≤ (|lam| + B0 + B1) * D * (q.2 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
                q.2.2.1.le
          _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
      linarith
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_right hs1 hD
    nlinarith [this]
  · -- the gradient
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun q => ?_
    show dist (dx1 (imgV ε lam b c σ hτ X.1) q.1 q.2) (dx1 (imgV ε lam b c σ hτ Y.1) q.1 q.2) ≤ _
    rw [dist_eq_norm, imgV_dx1 lam hH hτ X.2 q.1 q.2.2.1, imgV_dx1 lam hH hτ Y.2 q.1 q.2.2.1,
      ← heatDuhamelGrad_sub_sing hε hsX.sing hsY.sing q.1 q.2.2.1]
    refine (norm_heatDuhamelBoundedGrad_sing_le hε hgs q.1 q.2.2.1).trans ?_
    have h1 : (|lam| + B0) * ‖X.1 - Y.1‖ ≤ (|lam| + B0 + B1) * D :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 := hsqt q.2 q.2.2.2
    calc 4 * 2 ^ ((n : ℝ) / 2) * (√((q.2 : ℝ) / ε) * ((|lam| + B0) * ‖X.1 - Y.1‖) +
          2 * 0 * ε ^ (-(1 / 2 : ℝ)))
        ≤ 4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * ((|lam| + B0 + B1) * D)) := by
          rw [mul_zero, zero_mul, add_zero]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (by positivity) hsq) hc₁
      _ = 4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * ((|lam| + B0 + B1) * D) := by ring
      _ ≤ _ := hK
  · -- the Hessian
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun q => ?_
    show dist (dx2 (imgV ε lam b c σ hτ X.1) q.1 q.2) (dx2 (imgV ε lam b c σ hτ Y.1) q.1 q.2) ≤ _
    rw [dist_eq_norm]
    have hK0 : 0 ≤ 4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * ((|lam| + B0 + B1) * D) := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ ((hK0.trans hK)) fun e' => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
      imgV_dx2_apply lam hH hτ X.2 q.1 q.2.2.1 e e', imgV_dx2_apply lam hH hτ Y.2 q.1 q.2.2.1 e e',
      ← ContinuousLinearMap.sub_apply,
      ← heatDuhamelGrad_sub_sing hε ((hsX.dir e)) ((hsY.dir e)) q.1 q.2.2.1]
    have hks := isSingular_dirDeriv_sub lam hH hτ X.2 Y.2 e
    have h0 := norm_heatDuhamelBoundedGrad_sing_le hε hks q.1 q.2.2.1
    have h2 := hsqt q.2 q.2.2.2
    have h1 : (|lam| + B1 + B0) * ‖X.1 - Y.1‖ * ‖e‖ ≤ (|lam| + B0 + B1) * D * ‖e‖ := by
      have : (|lam| + B1 + B0) = |lam| + B0 + B1 := by ring
      rw [this]
    calc ‖heatDuhamelBoundedGrad ε (fun p => dirDeriv (gOf lam b c σ hτ X.1) e p -
          dirDeriv (gOf lam b c σ hτ Y.1) e p) q.1 q.2 e'‖
        ≤ ‖heatDuhamelBoundedGrad ε (fun p => dirDeriv (gOf lam b c σ hτ X.1) e p -
          dirDeriv (gOf lam b c σ hτ Y.1) e p) q.1 q.2‖ * ‖e'‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (4 * 2 ^ ((n : ℝ) / 2) * (√((q.2 : ℝ) / ε) * ((|lam| + B1 + B0) * ‖X.1 - Y.1‖ * ‖e‖) +
            2 * 0 * ε ^ (-(1 / 2 : ℝ)))) * ‖e'‖ := mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
      _ ≤ (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * ((|lam| + B0 + B1) * D * ‖e‖))) * ‖e'‖ := by
          rw [mul_zero, zero_mul, add_zero]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (by positivity) hsq) hc₁
      _ = (4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * ((|lam| + B0 + B1) * D)) * ‖e'‖ * ‖e‖ := by ring
      _ ≤ (1 / 2 * D) * ‖e'‖ * ‖e‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
            (norm_nonneg _)

end Map

end PDEBase.Parabolic

end
