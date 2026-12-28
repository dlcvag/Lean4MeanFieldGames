/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedBridge

/-!
# The relaxed problem `var3` and its class `𝒦` (packet P5, step 1; paper 1295–1322)

Record: `docs/proposals/GR-RELAX-1.md`. All definitions here are new and
internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28).

The paper's `𝒦` is the set of pairs `(v, α) ∈ BV(Q_T) × L^{q'}(Q_T)` with `∇v ∈ L^r(Q_T)` such that
`-v_t + H(x,∇v) ≤ α` in the distributional sense `eq:distribution` (tests `φ ≥ 0` in
`C_c^{1,0}((0,T] × Ω̄)`, with the terminal term `∫ u_T φ(T)`) and `v(T) ≤ u_T` in the trace sense.
The relaxed functional is `𝒦(v,α) = ∫∫ F*(t,x,α) - ∫ v(0) m₀ - ∫∫ j v`, with the traces of `v`.

* `RelaxedData`: a pair together with its witnesses `(g, τ, u0, uEnd, uLat)` of `IsAnisoBV`.
  The paper's `BV(Q_T)` and "trace" are data in the challenge's formulation (DESIGN, section 3);
  the witnesses are unique (`IsAnisoBV.*_unique`), so nothing depends on their choice
  (`relaxedK_congr`).
* `RelaxedData.IsAdmissible`: membership in `𝒦`. The hypotheses are as in the paper; the
  integrability of `H(x,∇v) φ` is stated (as in the challenge's `hj_sub`), so that `eq:distribution`
  is never a comparison of junk integrals. The paper's two conditions of `eq:fpgen` are both kept
  though the second one follows from the first (`RelaxedForms.lean`).
* `relaxedK`: the functional `𝒦`, with the real integral of `F*(α)` (integrable under the growth
  of `F*`, as for `primalI`).
* `relaxedValue`: `inf_{(v,α) ∈ 𝒦} 𝒦(v,α)` in `EReal`, the left side of `FinalDuality` (1337).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ}

/-- A pair `(v, α)` together with the witnesses `(g, τ, u0, uEnd, uLat)` of the BV structure of
`v` (spatial gradient, time measure, traces at `t = 0`, `t = T` and on the lateral boundary). -/
structure RelaxedData (N : ℕ) where
  /-- The function `v`. -/
  v : SpaceTime N → ℝ
  /-- The source `α`. -/
  α : SpaceTime N → ℝ
  /-- The spatial gradient `∇v`. -/
  g : SpaceTime N → Point N
  /-- The time derivative `v_t`, a finite signed measure. -/
  τ : SignedMeasure (SpaceTime N)
  /-- The trace `v(0,·)`. -/
  u0 : Point N → ℝ
  /-- The trace `v(T,·)`. -/
  uEnd : Point N → ℝ
  /-- The lateral trace of `v`. -/
  uLat : SpaceTime N → ℝ

/-- **Membership in `𝒦`** (`var3`, 1300–1313): `v` is of anisotropic bounded variation with the
witnesses of the data, `α ∈ L^{q'}`, `∇v ∈ L^r`, the Hamilton–Jacobi inequality `eq:distribution`
against nonnegative `C^{1,0}_c((0,T] × Ω̄)` tests, and `v(T) ≤ u_T` for the trace. -/
structure RelaxedData.IsAdmissible (a b : Point N) (T : ℝ) (H : Point N → Point N → ℝ)
    (uT : Point N → ℝ) (q r : ℝ) (d : RelaxedData N) : Prop where
  /-- `v ∈ BV(Q_T)`, with `∇v ∈ L¹` a.c. and the traces. -/
  bv : IsAnisoBV a b T d.v d.g d.τ d.u0 d.uEnd d.uLat
  /-- `α ∈ L^{q'}(Q_T)`. -/
  alpha_mem : MemLp d.α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)
  /-- `∇v ∈ L^r(Q_T)`, componentwise. -/
  grad_mem : ∀ i, MemLp (fun z => d.g z i) (ENNReal.ofReal r) (cylMeasure a b T)
  /-- `eq:distribution`, with the integrability of `H(x,∇v) φ`. -/
  hj : ∀ φ : TestTimeC1 N, (∀ z, 0 ≤ φ.toFun z) →
    Integrable (fun z => H z.2 (d.g z) * φ.toFun z) (cylMeasure a b T) ∧
    (∫ z, (d.v z * φ.dt z + H z.2 (d.g z) * φ.toFun z) ∂(cylMeasure a b T)) ≤
      (∫ z, d.α z * φ.toFun z ∂(cylMeasure a b T))
        + ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b)
  /-- `v(T) ≤ u_T` in the trace sense (`eq:fpgen`, second line). -/
  terminal : ∀ᵐ x ∂(boxMeasure a b), d.uEnd x ≤ uT x

/-- The functional `𝒦(v,α) = ∫∫ F*(t,x,α) - ∫ v(0,x) m₀(x) dx - ∫∫ j v` of `var3`, evaluated on the
traces `u0`, `uLat` of the data. -/
def relaxedK (a b : Point N) (T : ℝ) (f : ℝ → Point N → ℝ → ℝ) (m0 : Point N → ℝ)
    (j : SpaceTime N → ℝ) (d : RelaxedData N) : ℝ :=
  (∫ z, Fstar f z.1 z.2 (d.α z) ∂(cylMeasure a b T))
    - (∫ x, d.u0 x * m0 x ∂(boxMeasure a b))
    - ∫ z, j z * d.uLat z ∂(lateralMeasure a b T)

open scoped Classical in
/-- `inf_{(v,α) ∈ 𝒦} 𝒦(v,α)`, in `EReal`: the left side of `FinalDuality` (1337). -/
def relaxedValue (a b : Point N) (T : ℝ) (f : ℝ → Point N → ℝ → ℝ)
    (H : Point N → Point N → ℝ) (m0 : Point N → ℝ) (j : SpaceTime N → ℝ) (uT : Point N → ℝ)
    (q r : ℝ) : EReal :=
  ⨅ d : RelaxedData N,
    if d.IsAdmissible a b T H uT q r then ((relaxedK a b T f m0 j d : ℝ) : EReal) else ⊤

theorem relaxedValue_le {f : ℝ → Point N → ℝ → ℝ} {H : Point N → Point N → ℝ}
    {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r : ℝ}
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) :
    relaxedValue a b T f H m0 j uT q r ≤ ((relaxedK a b T f m0 j d : ℝ) : EReal) := by
  unfold relaxedValue
  refine (iInf_le _ d).trans ?_
  simp [hd]

/-- **The functional does not depend on the witnesses.** Two admissible data with the same `v` and
the same `α` (a.e.) have the same value, since the traces are unique a.e. (`T > 0`, nondegenerate
box). -/
theorem relaxedK_congr (hT : 0 < T) (hab : ∀ i, a i < b i) {f : ℝ → Point N → ℝ → ℝ}
    {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {d d' : RelaxedData N}
    (hd : IsAnisoBV a b T d.v d.g d.τ d.u0 d.uEnd d.uLat)
    (hd' : IsAnisoBV a b T d'.v d'.g d'.τ d'.u0 d'.uEnd d'.uLat) (hv : d.v = d'.v)
    (hα : d.α =ᵐ[cylMeasure a b T] d'.α) :
    relaxedK a b T f m0 j d = relaxedK a b T f m0 j d' := by
  have hd'' : IsAnisoBV a b T d.v d'.g d'.τ d'.u0 d'.uEnd d'.uLat := hv ▸ hd'
  have h0 : d.u0 =ᵐ[boxMeasure a b] d'.u0 := hd.initialTrace_unique hT hd''
  have hL : d.uLat =ᵐ[lateralMeasure a b T] d'.uLat := hd.lateralTrace_unique hab hd''
  unfold relaxedK
  have e1 : (∫ z, Fstar f z.1 z.2 (d.α z) ∂(cylMeasure a b T)) =
      ∫ z, Fstar f z.1 z.2 (d'.α z) ∂(cylMeasure a b T) :=
    integral_congr_ae (hα.mono fun z hz => by simp only [hz])
  have e2 : (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) = ∫ x, d'.u0 x * m0 x ∂(boxMeasure a b) :=
    integral_congr_ae (h0.mono fun z hz => by simp only [hz])
  have e3 : (∫ z, j z * d.uLat z ∂(lateralMeasure a b T)) =
      ∫ z, j z * d'.uLat z ∂(lateralMeasure a b T) :=
    integral_congr_ae (hL.mono fun z hz => by simp only [hz])
  rw [e1, e2, e3]

/-- A `C¹` test (which vanishes near `t = 0`) is a test of the class `C^{1,0}_c((0,T] × Ω̄)`. -/
def TestTimeC1.ofContDiff (φ : SpaceTime N → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hvan : ∃ δ > 0, ∀ t ≤ δ, ∀ x, φ (t, x) = 0) : TestTimeC1 N where
  toFun := φ
  dt := fun z => fderiv ℝ φ z (1, 0)
  continuous := hφ.continuous
  continuous_dt := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  hasDerivAt := fun t x => by
    have h := (hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact h
  vanishes_near_zero := hvan

end GomesRicciardiChallenge
end
