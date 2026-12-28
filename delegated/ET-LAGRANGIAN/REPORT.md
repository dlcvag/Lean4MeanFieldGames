# Report: `ET-LAGRANGIAN`

## 1. What Was Stated and Proved

All new formalizations live in `lean/AnalysisBase/Convex/Lagrangian.lean` (`namespace AnalysisBase.Convex`), matching the exact signatures proposed in `docs/proposals/ET-LAGRANGIAN.md`:

1. **`AnalysisBase.Convex.normal_solvable_iff_stable`** (Corollary III.2.1, Ekeland and Témam 1999, p. 52; proposed note `Duality-Normal-Solvable-Iff-Stable`):
   For a perturbation function `Φ ∈ Γ₀(V × Y)` (`IsProper Φ`, `ConvexOn` on `{z | Φ z < ⊤}`, `LowerSemicontinuous Φ`) on general real normed spaces `V` and `Y`, proves the three-way equivalence between:
   - `(i)` normality and solvability of both `𝒫` (`h(p) = ⨅ u, Φ(u, p)`) and `𝒫*` (`k(u*) = ⨅ p*, conjugate Φ (ustar.coprod pstar)`, with weak-star lower semicontinuity at `0 ∈ WeakDual ℝ V`),
   - `(ii)` stability of both `𝒫` (`(subdifferential h 0).Nonempty`) and `𝒫*` (`∃ u : V, NormedSpace.inclusionInDoubleDual ℝ V u ∈ subdifferential k 0`), and
   - `(iii)` stability and solvability of `𝒫`.
2. **`AnalysisBase.Convex.lagrangian`** (Definition III.3.1, Ekeland and Témam 1999, pp. 54–55; proposed note `Lagrangian`):
   Defines `lagrangian Φ u pstar = -(⨆ p : Y, ((pstar p : EReal) - Φ (u, p)))`.
3. **`AnalysisBase.Convex.lagrangian_concave_and_upperSemicontinuous`** and **`AnalysisBase.Convex.lagrangian_convex_fst`** (Lemma III.3.1, Ekeland and Témam 1999, p. 55; proposed notes `Lagrangian-Concave-And-Upper-Semicontinuous` and `Lagrangian-Convex-First`):
   - Proves for arbitrary `Φ : V × Y → EReal` and `u : V` that `p* ↦ L(u, p*)` is concave (`-L(u, ·)` has convex real epigraph, Footnote 1 on p. 55) and upper semicontinuous in both the dual norm topology on `StrongDual ℝ Y` and the weak-star topology on `WeakDual ℝ Y`.
   - Proves for any `Φ : V × Y → EReal` with convex real epigraph in `(V × Y) × ℝ` and any `pstar : StrongDual ℝ Y` that `u ↦ L(u, p*)` has convex real epigraph in `V × ℝ`.
4. **`AnalysisBase.Convex.isSaddlePointOn_lagrangian_iff`** (Proposition III.3.1, Ekeland and Témam 1999, p. 57; proposed note `Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal`):
   For `Φ ∈ Γ₀(V × Y)`, proves `IsSaddlePointOn Set.univ Set.univ (lagrangian Φ) ubar pstarbar` holds if and only if `ubar` solves `𝒫`, `pstarbar` solves `𝒫*`, and `inf 𝒫 = sup 𝒫*`.
5. **`AnalysisBase.Convex.primal_optimal_iff_exists_saddlePoint_of_stable`** (Proposition III.3.2, Ekeland and Témam 1999, pp. 57–58; proposed note `Lagrangian-Primal-Optimal-Iff-Saddle-Point`):
   For `Φ ∈ Γ₀(V × Y)` with `𝒫` stable (`(subdifferential (fun p => ⨅ u, Φ (u, p)) 0).Nonempty`), proves `ubar` solves `𝒫` if and only if there exists `pstarbar : StrongDual ℝ Y` such that `(ubar, pstarbar)` is a global saddle point of `lagrangian Φ`.

## 2. What Mathlib and the Library Already Had

- **Corollary I.4.1 (`F*** = F*`, printed p. 18):** Already formalized verbatim in the library as `AnalysisBase.Convex.conjugate_biconjugate_eq` in `lean/AnalysisBase/Convex/EkelandTemamBasics.lean` (lines 67–80). Per `TASK.md`, it was not restated in `Lagrangian.lean`.
- **Product dual pairing and saddle-point predicate:** Mathlib provides `ContinuousLinearMap.coprod` (`ustar.coprod pstar : StrongDual ℝ (V × Y)`, with `ContinuousLinearMap.coprod_comp_inl_inr`) and `IsSaddlePointOn` (`Mathlib.Order.SaddlePoint`), so no auxiliary dual-product or saddle-point definitions were needed.
- **Library perturbation/biconjugation/minimax building blocks:** Whereas `FenchelRockafellar.lean` and `Optimality.lean` specialize to the Section III.4 composite perturbation `f(x) + g(A x + z)`, `Biconjugation.lean` (`fenchel_moreau`), `Interfaces.lean` (`convexOn_iff_convex_real_epigraph`), and `Minimax.lean` (`isSaddlePointOn_iff_primal_dual_optimal`) apply directly on `V × Y` and `Y`, allowing equations (3.9), (3.11), and Proposition III.3.1 to be derived concisely.

## 3. What Is Left Out

Nothing is left out: item 1 (Corollary I.4.1) is already in `EkelandTemamBasics.lean`, and items 2–5 are all stated and proved in `Lagrangian.lean` without `sorry` or extra axioms.

## 4. New Definitions Requiring Owner Approval

- **`AnalysisBase.Convex.lagrangian`** (in `lean/AnalysisBase/Convex/Lagrangian.lean`, kept outside `Spec/` as instructed):
  ```lean
  noncomputable def lagrangian {V Y : Type*}
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (Φ : V × Y → EReal) (u : V) (pstar : StrongDual ℝ Y) : EReal :=
    -(⨆ p : Y, ((pstar p : EReal) - Φ (u, p)))
  ```

## 5. Mathematical Fidelity Notes and Counterexamples Checked

1. **Dual stability on non-reflexive normed spaces (Corollary III.2.1):** Ekeland and Témam place $(V, V^*)$ in separating duality so that the continuous dual of $(V^*, \sigma(V^*, V))$ is $V$ itself. On a non-reflexive Banach space such as $V = c_0$ with $Y = \{0\}$ and $k_0(u^*) = \sup_{N \ge 0} (\sum_{n=0}^N u^*_n - 2^{-(N+1)})$ on $\ell^1$, $\mathbf{1} = (1, 1, \dots) \in \ell^\infty \setminus c_0$ belongs to the norm-bidual subdifferential $\partial_{\text{norm}} k_0(0)$ while $\mathcal{P}$ has no solution in $c_0$ (full details in `docs/proposals/ET-LAGRANGIAN.md`). Expressing dual stability as `∃ u : V, NormedSpace.inclusionInDoubleDual ℝ V u ∈ subdifferential k 0` (matching `inverse_subgradient` in `Biconjugation.lean`) makes Corollary III.2.1 hold on all real normed spaces without adding reflexivity hypotheses, and reduces immediately to `(subdifferential k 0).Nonempty` when $V$ is reflexive.
2. **Extended-real epigraph convexity of `u ↦ L(u, p*)` (Lemma III.3.1):** Even for proper convex `Φ`, `L(u, p*)` can simultaneously take `⊤`, `⊥`, and finite values, so `.toReal` convexity fails on both `{u | L(u, p*) < ⊤}` and `{u | ⊥ < L(u, p*) ∧ L(u, p*) < ⊤}` (explicit counterexamples given in `docs/proposals/ET-LAGRANGIAN.md`). Using Ekeland and Témam's real-epigraph definition `Convex ℝ {q : V × ℝ | lagrangian Φ q.1 pstar ≤ (q.2 : EReal)}` (matching `eq_bot_or_eq_top_of_lsc_convex` in `EkelandTemamBasics.lean`) avoids all `.toReal` distortion.

## 6. Verification

- Verified exact verbatim match between every Lean signature in `docs/proposals/ET-LAGRANGIAN.md` and `lean/AnalysisBase/Convex/Lagrangian.lean`.
- `lake build AnalysisBase.Convex.Lagrangian check_axioms` passed cleanly.
- `lake exe check_axioms AnalysisBase.Convex.Lagrangian` passed (`OK (67 declarations)`).
- `python3 tools/mfg.py check` passed.
