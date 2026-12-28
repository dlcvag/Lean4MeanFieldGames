/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityFR

/-!
# The two variational problems of the paper, as objects (Problems `var1`, `var2`; 463–506)

Record: `docs/proposals/GR-DUALITY-2.md`. The challenge file of this package states the
rectangular theorem `thm:mainalt` only; the two variational problems of Section 3 (`var1`, `var2`)
are not in `Spec/`. They are defined here, on the paper side, for the proof of `dualityA` and
`dualityB`. All definitions are new and internal to the proof
(`docs/GR_GU_QUESTIONS.md`, question 28).

* `C1Cyl.val`, `C1Cyl.der`, `C1Cyl.dt`, `C1Cyl.grad`: a pair `v ∈ C¹(Q̄_T)` as a function on
  `ℝ × ℝᴺ` (zero off the closed cylinder) with its time derivative and gradient;
* `primalI`: the functional `𝓘(v) = ∫∫ F^*(t,x,-v_t + H(x,∇v)) - ∫ v(0,x) m₀ - ∫∫ j v` (`var1`);
* `termSet`: the set `𝓘` of `C¹` functions with `v(T,·) = u_T` (`eq:Iset`);
* `primalValue`: `inf_{v ∈ 𝓘} 𝓘(v)` in `EReal`;
* `IsAdmissible`: membership of `(m,w)` in `𝓜` (`var2`, `eq:fp`, `either`): `L¹` density and flux,
  `m ≥ 0`, and the weak continuity equation against every Lipschitz test `ξ` with `ξ(T,·) = 0`;
* `LagE`, `actionDens`, `actionM`: the Lagrangian `L(x,p) = H^*(x,-p)`, the density
  `F(m) + m L(w/m)` with the paper's vacuum convention (the library's `perspective`) and the
  action `𝓜(m,w)` of `def:M` in `EReal`;
* `dualValue`: `inf_{(m,w) ∈ 𝓜} 𝓜(m,w)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ}

/-- A `C¹` pair as a function on `ℝ × ℝᴺ` (zero off the closed cylinder). -/
def C1Cyl.val (v : C1Cyl a b T) : SpaceTime N → ℝ := extendByZero (closedCylinder a b T) v.1.1

/-- The derivative of a `C¹` pair, as a function on `ℝ × ℝᴺ` (zero off the closed cylinder). -/
def C1Cyl.der (v : C1Cyl a b T) : SpaceTime N → (SpaceTime N →L[ℝ] ℝ) :=
  extendDeriv (closedCylinder a b T) v.1.2

/-- `v_t`. -/
def C1Cyl.dt (v : C1Cyl a b T) (z : SpaceTime N) : ℝ := v.der z (1, 0)

/-- `∇v`. -/
def C1Cyl.grad (v : C1Cyl a b T) (z : SpaceTime N) : Point N :=
  fun i => v.der z (0, Pi.single i 1)

/-- The functional `𝓘` of Problem `var1` (463–473), on `C¹(Q̄_T)`. -/
def primalI (f : ℝ → Point N → ℝ → ℝ) (H : Point N → Point N → ℝ) (m0 : Point N → ℝ)
    (j : SpaceTime N → ℝ) (v : C1Cyl a b T) : ℝ :=
  (∫ z, Fstar f z.1 z.2 (-(v.dt z) + H z.2 (v.grad z)) ∂(cylMeasure a b T))
    - (∫ x, v.val (0, x) * m0 x ∂(boxMeasure a b))
    - ∫ z, j z * v.val z ∂(lateralMeasure a b T)

/-- The set `𝓘 = {v ∈ C¹(Q̄_T) : v(T,·) = u_T}` (`eq:Iset`). -/
def termSet (a b : Point N) (T : ℝ) (uT : Point N → ℝ) : Set (C1Cyl a b T) :=
  {v | ∀ x ∈ boxClosed a b, v.val (T, x) = uT x}

open scoped Classical in
/-- `inf_{v ∈ 𝓘} 𝓘(v)`, in `EReal`. -/
def primalValue (a b : Point N) (T : ℝ) (f : ℝ → Point N → ℝ → ℝ)
    (H : Point N → Point N → ℝ) (m0 : Point N → ℝ) (j : SpaceTime N → ℝ) (uT : Point N → ℝ) :
    EReal :=
  ⨅ v : C1Cyl a b T, if v ∈ termSet a b T uT then ((primalI f H m0 j v : ℝ) : EReal) else ⊤

/-- Membership in the set `𝓜` of Problem `var2` (481–492): `m, w` integrable, `m ≥ 0`, and the weak
continuity equation `either` against every `W^{1,∞}` test vanishing at `t = T`
(`TestLip`, the challenge's class). -/
structure IsAdmissible (a b : Point N) (T : ℝ) (m0 : Point N → ℝ) (j : SpaceTime N → ℝ)
    (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N) : Prop where
  integrable_m : Integrable m (cylMeasure a b T)
  integrable_w : ∀ i, Integrable (fun z => w z i) (cylMeasure a b T)
  nonneg_m : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z
  equation : ∀ ξ : TestLip N a b T,
    (∫ z, (m z * ξ.timeDeriv z + w z ⬝ ξ.spaceGrad z) ∂(cylMeasure a b T))
      + (∫ x, ξ.toFun (0, x) * m0 x ∂(boxMeasure a b))
      + ∫ z, j z * ξ.toFun z ∂(lateralMeasure a b T) = 0

/-- The Lagrangian `L(x,p) = H^*(x,-p)` (458), on `EuclideanSpace`. -/
def LagE (H : Point N → Point N → ℝ) (x : Point N) (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Hstar H x (-(WithLp.ofLp v))

/-- The integrand `F(t,x,m) + m L(x, w/m)` of `def:M`, with the paper's convention at `m = 0`
(`+∞` if `w ≠ 0`, `0` if `w = 0`) and `+∞` for `m < 0` (the perspective). -/
def actionDens (f : ℝ → Point N → ℝ → ℝ) (H : Point N → Point N → ℝ) (z : SpaceTime N) (m : ℝ)
    (w : Point N) : EReal :=
  (Fprim f z.1 z.2 m : EReal) + perspective (LagE H z.2) (m, toE w)

/-- The action `𝓜(m,w)` of `def:M` (495–505) in `EReal`: the extended integral of the density plus
the terminal pairing `∫ w ⬝ ∇u_T + ∫ u_T m₀ + ∫∫ u_T j` (the challenge's `terminalPairing`). -/
def actionM (a b : Point N) (T : ℝ) (f : ℝ → Point N → ℝ → ℝ) (H : Point N → Point N → ℝ)
    (m0 : Point N → ℝ) (j : SpaceTime N → ℝ) (uT : Point N → ℝ) (m : SpaceTime N → ℝ)
    (w : SpaceTime N → Point N) : EReal :=
  erealIntegral (cylMeasure a b T) (fun z => actionDens f H z (m z) (w z))
    + ((terminalPairing a b T m0 j uT w : ℝ) : EReal)

/-- `inf_{(m,w) ∈ 𝓜} 𝓜(m,w)`, in `EReal`. -/
def dualValue (a b : Point N) (T : ℝ) (f : ℝ → Point N → ℝ → ℝ) (H : Point N → Point N → ℝ)
    (m0 : Point N → ℝ) (j : SpaceTime N → ℝ) (uT : Point N → ℝ) : EReal :=
  ⨅ p : {p : (SpaceTime N → ℝ) × (SpaceTime N → Point N) //
      IsAdmissible a b T m0 j p.1 p.2}, actionM a b T f H m0 j uT p.1.1 p.1.2

end GomesRicciardiChallenge
end
