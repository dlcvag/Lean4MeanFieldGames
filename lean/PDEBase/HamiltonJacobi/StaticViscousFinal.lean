/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJStaticExistence
import PDEBase.HamiltonJacobi.StaticVanishingViscosity
import PDEBase.HamiltonJacobi.StaticViscousRate
import PDEBase.HamiltonJacobi.StaticComparisonLipschitz

/-!
# Corollary 1.28 and Theorem 1.42 of Tran's book, in final form

Source: H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Chapter 1,
`chapter1-HJ.tex`: the exercise on the static Bernstein bound (lines 1414 to 1437), Corollary 1.28
(lines 1442 to 1445), the paragraph before Theorem 1.42 (lines 2085 to 2098) and Theorem 1.42
(lines 2113 to 2122).

This file combines the ingredients proved elsewhere:

* existence and uniqueness of the bounded classical solution `uᵋ` of `u + H(x, Du) = ε Δu` with
  `‖Duᵋ‖ ≤ R`, `R` independent of `ε` (`viscous_hj_static_existence_coercive`);
* the vanishing viscosity limit (`static_vanishing_viscosity`);
* the comparison principle for a Lipschitz solution (`StaticComparisonLipschitz.lean`);
* the rate `√ε` (`static_viscous_rate`).

## Main statements

* `tran_corollary_1_28`: for `H` with `IsBoundedHamiltonian 3` and `IsCoercivePhi` there is a
  bounded Lipschitz viscosity solution `u` of `u + H(x, Du) = 0` on `ℝⁿ`; it is the only bounded
  continuous one; and the whole family `uᵋ` converges to it uniformly as `ε → 0`.
* `tran_theorem_1_42`: `‖uᵋ − u‖_∞ ≤ (n + L (R + 1)) √ε` for `0 < ε`, `ε n ≤ 1`, with `L` any
  Lipschitz constant of `H` on `ℝⁿ × B(0, R + 1)` in `x` and in `p`.
* `tran_theorem_1_42_conditional`: the same estimate for any `ε > 0` and any bounded classical
  solution with `‖Dw‖ ≤ G` (this is `static_viscous_rate`).
* `tran_corollary_1_28_plain`, `tran_theorem_1_42_plain`: the same two statements with the
  Hamiltonian assumptions written out (no `IsBoundedHamiltonian`, `IsCoercivePhi`, `hjPhi`).

## Hypotheses of the book that each statement uses

* Corollary 1.28 uses condition `con:H-static` (`H ∈ C²`, `H, D_pH` bounded and uniformly
  continuous on `ℝⁿ × B(0, R)`, and the coercivity `Φ = ½H² + D_xH · p → ∞`), strengthened as
  said below.
* Theorem 1.42 uses the coercivity `Lec7-coercivity of H` (the same `Φ → ∞`; the book cites the
  assumptions of the vanishing viscosity section) and `H ∈ Lip(ℝⁿ × B(0, R))` for each `R`.  In
  Lean the Lipschitz property is a hypothesis on `ℝⁿ × B(0, R + 1)` (with constant `L`); the
  existence of `L` follows from `IsBoundedHamiltonian 3` (`exists_lipschitz_ball`).

## Three differences from the book that hold throughout

1. `H ∈ C³` with `H` and its derivatives up to order 3 bounded on `ℝⁿ × B(0, R)` for every `R`
   (`IsBoundedHamiltonian 3`), where the book assumes `C²` and `BUC` bounds.
2. `0 < ε` and `ε n ≤ 1`, where the book says `ε ∈ (0, 1)`.  The classical solution `uᵋ` is only
   constructed for `ε n ≤ 1` (the gradient bound of the exercise uses `ε n ≤ 1`).  For `ε n > 1`
   nothing is constructed here; the estimate for an arbitrary bounded classical solution is
   `tran_theorem_1_42_conditional`.
3. The existence of `uᵋ` is proved (as the large-time limit of the discounted evolution), not
   quoted, with `uᵋ ∈ C²` and bounded `D²uᵋ`, where the book says "smooth" (`C³` is not proved).
   Uniqueness of `uᵋ` is among `C²` functions that are bounded with bounded gradient.

The viscosity solution `u` is the constructed one: bounded, `R`-Lipschitz, and unique among
bounded continuous viscosity solutions (the book's "unique Lipschitz solution"; its class is
larger, and Lemma 1.32 is not needed).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open PDEBase.Parabolic

variable {n : ℕ} {H : Eucl n → Eucl n → ℝ}

/-! ### Lipschitz and uniform continuity of `H` on balls -/

/-- `H` is `C₁`-Lipschitz in the pair `(x, p)` on `ℝⁿ × B(0, R)` when `‖DH‖ ≤ C₁` there. -/
theorem ham_abs_sub_le_pair {R C0 C1 C2 : ℝ} (hH : ContDiff ℝ 1 (hamF H))
    (hb : HamBounds H R C0 C1 C2) {x y p q : Eucl n} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    |H x p - H y q| ≤ C1 * ‖((x, p) : Eucl n × Eucl n) - (y, q)‖ := by
  have h := (convex_ham_domain (n := n) R).norm_image_sub_le_of_norm_fderiv_le (f := hamF H)
    (C := C1) (x := (y, q)) (y := (x, p))
    (fun z _ => (hH.differentiable (by norm_num)) z)
    (fun z hz => (hb z.1 z.2 hz).2.1) (show ‖(y, q).2‖ ≤ R from hq) (show ‖(x, p).2‖ ≤ R from hp)
  simpa [hamF, Real.norm_eq_abs] using h

/-- A bounded `C³` Hamiltonian is Lipschitz in `x` and in `p` on `ℝⁿ × B(0, G)`. -/
theorem exists_lipschitz_ball (hH : IsBoundedHamiltonian 3 H) {G : ℝ} (hG : 0 ≤ G) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ x y p : Eucl n, ‖p‖ ≤ G → |H x p - H y p| ≤ L * ‖x - y‖) ∧
      (∀ x p q : Eucl n, ‖p‖ ≤ G → ‖q‖ ≤ G → |H x p - H x q| ≤ L * ‖p - q‖) := by
  obtain ⟨C0, C1, C2, -, hC1, -, hb⟩ := hH.exists_hamBounds (k := 3) (by norm_num) hG
  have h1 : ContDiff ℝ 1 (hamF H) := hH.contDiff.of_le (by norm_num)
  refine ⟨C1, hC1, fun x y p hp => ?_, fun x p q hp hq => ?_⟩
  · have := ham_abs_sub_le_pair h1 hb (x := x) (y := y) (p := p) (q := p) hp hp
    simpa [Prod.norm_def] using this
  · have := ham_abs_sub_le_pair h1 hb (x := x) (y := x) (p := p) (q := q) hp hq
    simpa [Prod.norm_def] using this

/-- `H` is uniformly continuous on `ℝⁿ × B(0, R)`, the hypothesis of the comparison principle. -/
theorem ham_uniformContinuousOn (hH : IsBoundedHamiltonian 3 H) :
    ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball (0 : Eucl n) R) := by
  intro R hR
  obtain ⟨C0, C1, C2, -, hC1, -, hb⟩ := hH.exists_hamBounds (k := 3) (by norm_num) hR.le
  have h1 : ContDiff ℝ 1 (hamF H) := hH.contDiff.of_le (by norm_num)
  have hlip : LipschitzOnWith C1.toNNReal (Function.uncurry H)
      (Set.univ ×ˢ Metric.closedBall (0 : Eucl n) R) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb' => ?_
    have := ham_abs_sub_le_pair h1 hb (x := a.1) (y := b.1) (p := a.2) (q := b.2)
      (by simpa using ha.2) (by simpa using hb'.2)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC1]
    simpa [Function.uncurry] using this
  exact hlip.uniformContinuousOn.mono (Set.prod_mono subset_rfl Metric.ball_subset_closedBall)

/-! ### The vanishing viscosity limit from classical solutions -/

/-- Existence of a bounded Lipschitz static viscosity solution as a limit of the classical
solutions `uᵋ`, along `εₖ = 1 / (n (k + 2))`, with the bounds of the classical solutions. -/
theorem static_viscous_limit_exists (hn : 0 < n) (hH : IsBoundedHamiltonian 3 H) {h0 R : ℝ}
    (hex : ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∃ w : Eucl n → ℝ, ContDiff ℝ 2 w ∧
      (∀ x, |w x| ≤ h0) ∧ (∀ x, ‖gradient w x‖ ≤ R) ∧
      ∀ x : Eucl n, w x + H x (gradient w x) -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0) :
    ∃ u : Eucl n → ℝ, (∀ x, |u x| ≤ h0) ∧ (∀ x y, |u x - u y| ≤ R * ‖x - y‖) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u := by
  choose! W hW using hex
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set ε : ℕ → ℝ := fun k => 1 / ((n : ℝ) * ((k : ℝ) + 2)) with hε
  have hεpos : ∀ k, 0 < ε k := fun k => by simp only [hε]; positivity
  have hεn : ∀ k, ε k * n ≤ 1 := fun k => by
    have : ε k * n = 1 / ((k : ℝ) + 2) := by simp only [hε]; field_simp
    rw [this, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop (h1.const_mul_atTop hnR)
  have hHc : Continuous fun q : Eucl n × Eucl n => H q.1 q.2 :=
    (hH.contDiff.continuous : Continuous (hamF H))
  obtain ⟨σ, g, hσ, hlim, -, -, hsol⟩ := static_vanishing_viscosity (H := H) hHc
    (u := fun k => W (ε k)) hεpos hεt (fun k => (hW _ (hεpos k) (hεn k)).1)
    (fun k x => (hW _ (hεpos k) (hεn k)).2.2.2 x) (C := max h0 R)
    (fun k x => ((hW _ (hεpos k) (hεn k)).2.1 x).trans (le_max_left _ _))
    (fun k x => ((hW _ (hεpos k) (hεn k)).2.2.1 x).trans (le_max_right _ _))
  have hgc : Continuous g :=
    hlim.continuous (Eventually.of_forall fun j =>
      (hW _ (hεpos (σ j)) (hεn (σ j))).1.continuous).frequently
  have hpt : ∀ x, Tendsto (fun j => W (ε (σ j)) x) atTop (𝓝 (g x)) := fun x =>
    tendsto_apply_of_tendstoLocallyUniformly (u := fun j => W (ε (σ j))) hlim hgc
      (σ := id) tendsto_id (tendsto_const_nhds (x := x))
  have hlip : ∀ k x y, |W (ε k) x - W (ε k) y| ≤ R * ‖x - y‖ := by
    intro k x y
    have hw := (hW _ (hεpos k) (hεn k))
    have h := (convex_univ (𝕜 := ℝ) (E := Eucl n)).norm_image_sub_le_of_norm_fderiv_le
      (f := W (ε k)) (C := R) (fun z _ => hw.1.differentiable (by simp) z)
      (fun z _ => by rw [← norm_gradient_eq]; exact hw.2.2.1 z) (mem_univ y) (mem_univ x)
    rw [Real.norm_eq_abs] at h
    simpa [mul_comm] using h
  refine ⟨g, fun x => ?_, fun x y => ?_, hsol⟩
  · exact le_of_tendsto (hpt x).abs
      (Eventually.of_forall fun j => (hW _ (hεpos _) (hεn _)).2.1 x)
  · exact le_of_tendsto ((hpt x).sub (hpt y)).abs (Eventually.of_forall fun j => hlip _ x y)

/-! ### Uniqueness among bounded continuous viscosity solutions -/

/-- A bounded Lipschitz viscosity solution of `u + H(x, Du) = 0` on `ℝⁿ` is the only bounded
continuous one (comparison for a Lipschitz solution, Remark 1.21, item 3). -/
theorem static_unique_of_lipschitz (hH : IsBoundedHamiltonian 3 H) {h0 R : ℝ} (hR : 0 ≤ R)
    {u w : Eucl n → ℝ} (hu_bd : ∀ x, |u x| ≤ h0) (hu_lip : ∀ x y, |u x - u y| ≤ R * ‖x - y‖)
    (hu : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)
    (hwc : Continuous w) (hwb : ∃ C, ∀ x, |w x| ≤ C)
    (hw : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) w) : w = u := by
  have hL : LipschitzWith R.toNNReal u := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hR]
    exact hu_lip x y
  have hucont : Continuous u := hL.continuous
  have hub : Bornology.IsBounded (Set.range u) :=
    isBounded_iff_forall_norm_le.2 ⟨h0, by rintro _ ⟨x, rfl⟩; simpa using hu_bd x⟩
  obtain ⟨Cw, hCw⟩ := hwb
  have hwbd : Bornology.IsBounded (Set.range w) :=
    isBounded_iff_forall_norm_le.2 ⟨Cw, by rintro _ ⟨x, rfl⟩; simpa using hCw x⟩
  have huc := ham_uniformContinuousOn hH
  funext x
  refine le_antisymm ?_ ?_
  · exact staticViscosity_comparison_of_lipschitz_right huc hwbd hwc hub hL hw.1 hu.2 x
  · exact staticViscosity_comparison_of_lipschitz_left huc hub hL hwbd hwc hu.1 hw.2 x

/-! ### The rate for the constructed solutions -/

/-- **The rate `√ε`, conditional form** (Theorem 1.42 for an arbitrary bounded classical solution
`w` with `‖Dw‖ ≤ G`, any `ε > 0`).  It is `static_viscous_rate` with the Lipschitz constant
obtained from `IsBoundedHamiltonian 3`.

Source: `chapter1-HJ.tex`, Theorem 1.42, lines 2113 to 2122.  Differences from the book: the
solution `w` and its gradient bound are hypotheses (not constructed), so no restriction `ε n ≤ 1`
or `ε < 1` is needed; the constant `C = n + L (G + 1)` is explicit, with `L` a Lipschitz constant
of `H` on `ℝⁿ × B(0, G + 1)`, which exists for `IsBoundedHamiltonian 3`; `u` is any bounded
continuous viscosity solution (not assumed Lipschitz). -/
theorem tran_theorem_1_42_conditional (hH : IsBoundedHamiltonian 3 H) {G : ℝ} (hG : 0 ≤ G) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ε : ℝ, 0 < ε → ∀ w u : Eucl n → ℝ, ContDiff ℝ 2 w →
      (∃ C, ∀ x, |w x| ≤ C) → (∀ x, ‖gradient w x‖ ≤ G) →
      (∀ x : Eucl n, w x + H x (gradient w x) -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0) →
      Continuous u → (∃ C, ∀ x, |u x| ≤ C) →
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u →
      ∀ x, |w x - u x| ≤ (n + L * (G + 1)) * Real.sqrt ε := by
  obtain ⟨L, hL, hx, hp⟩ := exists_lipschitz_ball hH (by linarith : 0 ≤ G + 1)
  exact ⟨L, hL, fun ε hε w u hw hwb hwg hweq hu hub hsol =>
    static_viscous_rate hε hL hx hp hw hwb hwg hweq hu hub hsol⟩

/-! ### Corollary 1.28 -/

/-- **Corollary 1.28 of Tran's book, with the whole family.**  Let `0 < n`, `H` with
`IsBoundedHamiltonian 3` and `IsCoercivePhi`.  There are `R ≥ 0` and a function `u` on `ℝⁿ` with
`|u| ≤ sup_y |H(y, 0)|`, `|u(x) − u(y)| ≤ R ‖x − y‖`, `u` a static viscosity solution of
`u + H(x, Du) = 0` on `ℝⁿ`, such that

* `u` is the only bounded continuous viscosity solution;
* for every `ε > 0` with `ε n ≤ 1` there is a bounded `C²` solution `w` of
  `w + H(x, Dw) = ε Δw` with `|w| ≤ sup |H(·, 0)|` and `‖Dw‖ ≤ R` (the same `R` for all `ε`), and
  it is the only `C²` solution that is bounded with bounded gradient;
* for any choice of such solutions `v ε`, `v ε → u` uniformly on `ℝⁿ` as `ε → 0`
  (the whole family, not a subsequence).

Source: `chapter1-HJ.tex`, Corollary 1.28, lines 1442 to 1445 (existence of a Lipschitz viscosity
solution; the exercise at lines 1417 to 1437 gives the bounds), and the sentences at lines 2085
to 2098 (uniqueness and convergence of the whole family).

Differences from the book: `H ∈ C³` with bounded derivatives, where the book has `C²` and `BUC`
(`IsBoundedHamiltonian 3`); the coercivity is `IsCoercivePhi` as in the book; `ε n ≤ 1` where
the book says `ε ∈ (0, 1)`; the solutions `uᵋ` are constructed here (`C²`, not "smooth") with
uniqueness among bounded `C²` functions with bounded gradient; the book's uniqueness class for `u`
is the Lipschitz ones, here the larger class of bounded continuous solutions (Remark 1.21 item 3);
no `ε` in `(1/n, 1)` is covered by the constructed family. -/
theorem tran_corollary_1_28 (hn : 0 < n) (hH : IsBoundedHamiltonian 3 H) (hΦ : IsCoercivePhi H) :
    ∃ (R : ℝ) (u : Eucl n → ℝ), 0 ≤ R ∧ (∀ x, |u x| ≤ ⨆ y, |H y 0|) ∧
      (∀ x y, |u x - u y| ≤ R * ‖x - y‖) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u ∧
      (∀ w : Eucl n → ℝ, Continuous w → (∃ C, ∀ x, |w x| ≤ C) →
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) w → w = u) ∧
      (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∃ w : Eucl n → ℝ, ContDiff ℝ 2 w ∧
        (∀ x, |w x| ≤ ⨆ y, |H y 0|) ∧ (∀ x, ‖gradient w x‖ ≤ R) ∧
        (∀ x : Eucl n, w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) ∧
        ∀ v : Eucl n → ℝ, ContDiff ℝ 2 v → (∃ C, ∀ x, |v x| ≤ C) →
          (∃ G, ∀ x, ‖gradient v x‖ ≤ G) →
          (∀ x : Eucl n, v x + H x (gradient v x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) → ∀ x, v x = w x) ∧
      ∀ v : ℝ → Eucl n → ℝ,
        (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ContDiff ℝ 2 (v ε) ∧ (∃ C, ∀ x, |v ε x| ≤ C) ∧
          (∃ G, ∀ x, ‖gradient (v ε) x‖ ≤ G) ∧
          ∀ x : Eucl n, v ε x + H x (gradient (v ε) x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (v ε)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) →
        ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε * n ≤ 1 →
          ∀ x, |v ε x - u x| < δ := by
  obtain ⟨R, hR, hex0⟩ := viscous_hj_static_existence_coercive hn hH hΦ
  have hex : ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∃ w : Eucl n → ℝ, ContDiff ℝ 2 w ∧
      (∀ x, |w x| ≤ ⨆ y, |H y 0|) ∧ (∀ x, ‖gradient w x‖ ≤ R) ∧
      (∀ x : Eucl n, w x + H x (gradient w x) -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0) ∧
      ∀ v : Eucl n → ℝ, ContDiff ℝ 2 v → (∃ C, ∀ x, |v x| ≤ C) →
        (∃ G, ∀ x, ‖gradient v x‖ ≤ G) →
        (∀ x : Eucl n, v x + H x (gradient v x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) → ∀ x, v x = w x := by
    intro ε hε hεn
    obtain ⟨w, h1, h2, h3, -, h5, h6⟩ := hex0 ε hε hεn
    exact ⟨w, h1, h2, h3, h5, h6⟩
  obtain ⟨u, hu0, hulip, husol⟩ := static_viscous_limit_exists hn hH
    (fun ε hε hεn => by
      obtain ⟨w, h1, h2, h3, h5, -⟩ := hex ε hε hεn
      exact ⟨w, h1, h2, h3, h5⟩)
  have hubd : ∃ C, ∀ x, |u x| ≤ C := ⟨_, hu0⟩
  have hucont : Continuous u := by
    have hL : LipschitzWith R.toNNReal u := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hR]
      exact hulip x y
    exact hL.continuous
  obtain ⟨L, hL, hLx, hLp⟩ := exists_lipschitz_ball hH (by linarith : 0 ≤ R + 1)
  refine ⟨R, u, hR, hu0, hulip, husol, fun w hwc hwb hw =>
    static_unique_of_lipschitz hH hR hu0 hulip husol hwc hwb hw, hex, ?_⟩
  intro v hv δ hδ
  set K : ℝ := (n + L * (R + 1)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(δ / (K + 1)) ^ 2, by positivity, fun ε hε hεle hεn x => ?_⟩
  obtain ⟨hv1, hv2, hv3, hv4⟩ := hv ε hε hεn
  obtain ⟨w, hw1, hw2, hw3, hw4, hwu⟩ := hex ε hε hεn
  have hvw : v ε = w := funext fun x => hwu (v ε) hv1 hv2 hv3 hv4 x
  have hrate := static_viscous_rate hε hL hLx hLp hw1 ⟨_, hw2⟩ hw3 hw4 hucont hubd husol x
  rw [← hvw] at hrate
  have hsq : Real.sqrt ε ≤ δ / (K + 1) := by
    calc Real.sqrt ε ≤ Real.sqrt ((δ / (K + 1)) ^ 2) := Real.sqrt_le_sqrt hεle
      _ = δ / (K + 1) := Real.sqrt_sq (by positivity)
  calc |v ε x - u x| ≤ K * Real.sqrt ε := hrate
    _ ≤ K * (δ / (K + 1)) := mul_le_mul_of_nonneg_left hsq hK0
    _ < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-! ### Theorem 1.42 -/

/-- **Theorem 1.42 of Tran's book, the rate `√ε`.**  Let `0 < n`, `H` with `IsBoundedHamiltonian 3`
and `IsCoercivePhi`.  There is `R ≥ 0` (independent of `ε`) such that

* there is a bounded continuous viscosity solution `u` of `u + H(x, Du) = 0` (Corollary 1.28);
* for each `ε > 0` with `ε n ≤ 1` there is a bounded `C²` solution `w` of `w + H(x, Dw) = ε Δw` with
  `‖Dw‖ ≤ R`;
* there is `L ≥ 0` with `H` `L`-Lipschitz in `x` and in `p` on `ℝⁿ × B(0, R + 1)`;
* for every such `L`, every `ε > 0` with `ε n ≤ 1`, every bounded `C²` solution `w` with bounded
  gradient of the viscous equation and every bounded continuous viscosity solution `u` of the
  static equation,
  `|w(x) − u(x)| ≤ (n + L (R + 1)) √ε` for all `x`.

Source: `chapter1-HJ.tex`, Theorem 1.42, lines 2113 to 2122 (proved at lines 2123 to 2230).

Differences from the book: `H ∈ C³` with bounded derivatives (`IsBoundedHamiltonian 3`) where the
book has `C²`, the coercivity `Lec7-coercivity of H` (`IsCoercivePhi`) and `H ∈ Lip(ℝⁿ × B(0, R))`
for each `R`; here the Lipschitz hypothesis is on the ball `B(0, R + 1)` only and is also a
consequence of `IsBoundedHamiltonian 3`; `0 < ε`, `ε n ≤ 1` where the book says `ε ∈ (0, 1)` (for
`ε n > 1` no solution is constructed, see `tran_theorem_1_42_conditional` for the estimate for any
bounded classical solution, any `ε > 0`); the solution `uᵋ` is unique among bounded `C²` solutions
with bounded gradient (so every such `w` is the book's `uᵋ`, of gradient at most `R`); `u` may be
any bounded continuous viscosity solution (it is unique, Corollary 1.28), and the constant is
explicit. -/
theorem tran_theorem_1_42 (hn : 0 < n) (hH : IsBoundedHamiltonian 3 H) (hΦ : IsCoercivePhi H) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∃ u : Eucl n → ℝ, Continuous u ∧ (∃ C, ∀ x, |u x| ≤ C) ∧
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) ∧
      (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∃ w : Eucl n → ℝ, ContDiff ℝ 2 w ∧ (∃ C, ∀ x, |w x| ≤ C) ∧
        (∀ x, ‖gradient w x‖ ≤ R) ∧
        ∀ x : Eucl n, w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) ∧
      (∃ L : ℝ, 0 ≤ L ∧ (∀ x y p : Eucl n, ‖p‖ ≤ R + 1 → |H x p - H y p| ≤ L * ‖x - y‖) ∧
        ∀ x p q : Eucl n, ‖p‖ ≤ R + 1 → ‖q‖ ≤ R + 1 → |H x p - H x q| ≤ L * ‖p - q‖) ∧
      ∀ L : ℝ, 0 ≤ L → (∀ x y p : Eucl n, ‖p‖ ≤ R + 1 → |H x p - H y p| ≤ L * ‖x - y‖) →
        (∀ x p q : Eucl n, ‖p‖ ≤ R + 1 → ‖q‖ ≤ R + 1 → |H x p - H x q| ≤ L * ‖p - q‖) →
        ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∀ w u : Eucl n → ℝ, ContDiff ℝ 2 w →
          (∃ C, ∀ x, |w x| ≤ C) → (∃ G, ∀ x, ‖gradient w x‖ ≤ G) →
          (∀ x : Eucl n, w x + H x (gradient w x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) →
          Continuous u → (∃ C, ∀ x, |u x| ≤ C) →
          IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u →
          ∀ x, |w x - u x| ≤ (n + L * (R + 1)) * Real.sqrt ε := by
  obtain ⟨R, u, hR, hu0, hulip, husol, -, hex, -⟩ := tran_corollary_1_28 hn hH hΦ
  have hucont : Continuous u := by
    have hL : LipschitzWith R.toNNReal u := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hR]
      exact hulip x y
    exact hL.continuous
  refine ⟨R, hR, ⟨u, hucont, ⟨_, hu0⟩, husol⟩, fun ε hε hεn => ?_,
    exists_lipschitz_ball hH (by linarith : 0 ≤ R + 1), ?_⟩
  · obtain ⟨w, h1, h2, h3, h4, -⟩ := hex ε hε hεn
    exact ⟨w, h1, ⟨_, h2⟩, h3, h4⟩
  · intro L hL hLx hLp ε hε hεn w u' hw hwb hwg hweq hu' hu'b hu'sol
    obtain ⟨w₀, hw1, hw2, hw3, hw4, hwu⟩ := hex ε hε hεn
    obtain ⟨C, hC⟩ := hwb
    have hww : w = w₀ := funext fun x => hwu w hw ⟨C, hC⟩ hwg hweq x
    subst hww
    exact static_viscous_rate hε hL hLx hLp hw ⟨_, hw2⟩ hw3 hweq hu' hu'b hu'sol

/-! ### The same statements with the Hamiltonian assumptions written out -/

/-- `tran_corollary_1_28` with `IsBoundedHamiltonian 3`, `IsCoercivePhi` and `hjPhi` unfolded:
`H` is `C³` on `ℝⁿ × ℝⁿ`, its derivatives up to order 3 are bounded on `ℝⁿ × B(0, R)` for each
`R`, and `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p → ∞` as `|p| → ∞`, uniformly in `x`
(`D_xH(x, p) · p` is `D H (x, p) (p, 0)`). -/
theorem tran_corollary_1_28_plain {n : ℕ} {H : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → ℝ} (hn : 0 < n)
    (hcont : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2))
    (hbd : ∀ R : ℝ, ∃ C : ℝ, ∀ x p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R → ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        H z.1 z.2) (x, p)‖ ≤ C)
    (hcoer : ∀ N : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ x p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ →
      N ≤ 1 / 2 * H x p ^ 2 + fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) => H z.1 z.2) (x, p) (p, 0)) :
    ∃ (R : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ), 0 ≤ R ∧ (∀ x, |u x| ≤ ⨆ y, |H y 0|) ∧
      (∀ x y, |u x - u y| ≤ R * ‖x - y‖) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u ∧
      (∀ w : EuclideanSpace ℝ (Fin n) → ℝ, Continuous w → (∃ C, ∀ x, |w x| ≤ C) →
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) w → w = u) ∧
      (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 w ∧
        (∀ x, |w x| ≤ ⨆ y, |H y 0|) ∧ (∀ x, ‖gradient w x‖ ≤ R) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) ∧
        ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 v → (∃ C, ∀ x, |v x| ≤ C) →
          (∃ G, ∀ x, ‖gradient v x‖ ≤ G) →
          (∀ x : EuclideanSpace ℝ (Fin n), v x + H x (gradient v x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) → ∀ x, v x = w x) ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ContDiff ℝ 2 (v ε) ∧ (∃ C, ∀ x, |v ε x| ≤ C) ∧
          (∃ G, ∀ x, ‖gradient (v ε) x‖ ≤ G) ∧
          ∀ x : EuclideanSpace ℝ (Fin n), v ε x + H x (gradient (v ε) x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (v ε)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) →
        ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε * n ≤ 1 →
          ∀ x, |v ε x - u x| < δ :=
  tran_corollary_1_28 hn ⟨hcont, hbd⟩ hcoer

/-- `tran_theorem_1_42` with `IsBoundedHamiltonian 3`, `IsCoercivePhi` and `hjPhi` unfolded (as in
`tran_corollary_1_28_plain`). -/
theorem tran_theorem_1_42_plain {n : ℕ} {H : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → ℝ} (hn : 0 < n)
    (hcont : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2))
    (hbd : ∀ R : ℝ, ∃ C : ℝ, ∀ x p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R → ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        H z.1 z.2) (x, p)‖ ≤ C)
    (hcoer : ∀ N : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ x p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ →
      N ≤ 1 / 2 * H x p ^ 2 + fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) => H z.1 z.2) (x, p) (p, 0)) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, Continuous u ∧ (∃ C, ∀ x, |u x| ≤ C) ∧
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) ∧
      (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 w ∧
        (∃ C, ∀ x, |w x| ≤ C) ∧ (∀ x, ‖gradient w x‖ ≤ R) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) ∧
      (∃ L : ℝ, 0 ≤ L ∧
        (∀ x y p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R + 1 → |H x p - H y p| ≤ L * ‖x - y‖) ∧
        ∀ x p q : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R + 1 → ‖q‖ ≤ R + 1 →
          |H x p - H x q| ≤ L * ‖p - q‖) ∧
      ∀ L : ℝ, 0 ≤ L →
        (∀ x y p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R + 1 → |H x p - H y p| ≤ L * ‖x - y‖) →
        (∀ x p q : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R + 1 → ‖q‖ ≤ R + 1 →
          |H x p - H x q| ≤ L * ‖p - q‖) →
        ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∀ w u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 w →
          (∃ C, ∀ x, |w x| ≤ C) → (∃ G, ∀ x, ‖gradient w x‖ ≤ G) →
          (∀ x : EuclideanSpace ℝ (Fin n), w x + H x (gradient w x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) →
          Continuous u → (∃ C, ∀ x, |u x| ≤ C) →
          IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u →
          ∀ x, |w x - u x| ≤ (n + L * (R + 1)) * Real.sqrt ε :=
  tran_theorem_1_42 hn ⟨hcont, hbd⟩ hcoer

end PDEBase.HamiltonJacobi

end
