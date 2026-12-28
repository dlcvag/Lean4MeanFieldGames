# Fidelity audit: `Calibrated-Curve`

Rechecked on 13 December 2026 against fingerprint `359fc271f7234aaecefd8afc015bb100be70a28b3f0ca1795f4d6d0b5ae29e14` (replacing the earlier FAIL at `eb5f3f91`). Commit `de41855ec` (logged in `docs/SPEC_CHANGES.md`, 13 December 2026) resolved both prior defects by adding `Set.Icc a b ⊆ I` and `AbsolutelyContinuousOnInterval γ a b` to `PDEBase.Control.IsCalibratedOn` (`lean/PDEBase/Spec/Control/EulerLagrangeFlow.lean:44-51`) and updating `vault/PDEBase/Control/Calibrated-Curve.md` accordingly.

Verdict: PASS

- **Note:** `vault/PDEBase/Control/Calibrated-Curve.md`
- **Lean declaration:** `PDEBase.Control.IsCalibratedOn` (`lean/PDEBase/Spec/Control/EulerLagrangeFlow.lean:44-51`)
- **Challenge:** none (library specification definition in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), identity `char` (`literature/books/Tran2021/chapter-weakkam.tex`, lines 219–223) and Remark 7.47 (`chapter-weakkam.tex`, lines 2069–2085), with owner decisions 2 and 6 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 205–218, 884, 888) and `docs/SPEC_CHANGES.md` (13 December 2026)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `359fc271f7234aaecefd8afc015bb100be70a28b3f0ca1795f4d6d0b5ae29e14`

## Source definition (premises first)

In `literature/books/Tran2021/chapter-weakkam.tex`, lines 219–223, a $C^1$ backward characteristic $\xi : (-\infty, 0] \to \mathbb{T}^n$ of a cell solution $v$ satisfies the identity `char`:
$$v(\xi(t_1)) - v(\xi(t_2)) = \int_{t_2}^{t_1} \bigl(L(\xi(t), \xi'(t)) + \overline{H}(0)\bigr)\,dt \qquad \text{for all } t_2 < t_1 \le 0.$$
Remark 7.47 (`chapter-weakkam.tex`, lines 2069–2085) extends this terminology to two-sided minimizers $\gamma : (-\infty, \infty) \to \mathbb{T}^n$ satisfying the same identity on all of $\mathbb{R}$, calling them calibrated curves on $\mathbb{R}$. Throughout the book, calibrated curves are $C^1$ (hence locally absolutely continuous) on an interval of times, so their derivative exists almost everywhere and the action is defined cleanly. Owner decisions 2 and 6 (`docs/proposals/TRAN-CH7-STATEMENTS.md`) parameterize the level `c` and time set `I` in a `Spec/` definition.

## Binder and parameter table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (lifted to $\mathbb{R}^n$). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L(x, v)$ (`chapter-weakkam.tex`, line 220). |
| `(c : ℝ)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions 2 and 6, lines 211–215, 884, 888)` | Level parameter $c$ standing in for $\overline{H}(0)$. |
| `(u : EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Function $u$ (generalizing the cell solution $v$). |
| `(γ : ℝ → EuclideanSpace ℝ (Fin n))` | `source` | Curve $\gamma$ lifted to $\mathbb{R}^n$. |
| `(I : Set ℝ)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 6, lines 211–215, 888; docs/SPEC_CHANGES.md, 13 December 2026)` | Time interval $I \subseteq \mathbb{R}$; `Set.Icc a b ⊆ I` enforces order-connectedness when `IsCalibratedOn` holds. |

## Separate definition verdicts

1. **Body — PASS:**
   `∀ a ∈ I, ∀ b ∈ I, a ≤ b → Set.Icc a b ⊆ I ∧ AbsolutelyContinuousOnInterval γ a b ∧ IntervalIntegrable (fun s => L (γ s) (derivWithin γ I s)) MeasureTheory.volume a b ∧ u (γ b) - u (γ a) = ∫ s in a..b, (L (γ s) (derivWithin γ I s) + c)`.
   Requiring `Set.Icc a b ⊆ I` and `AbsolutelyContinuousOnInterval γ a b` eliminates both earlier defects: discontinuous step functions, Cantor functions, and nowhere-differentiable curves can no longer satisfy calibration via `derivWithin = 0`, and non-interval sets `I` with gaps such as `{0, 1}` are rejected whenever `I` has two distinct points. For any `a < b` in `I`, `(a, b) ⊆ [a, b] ⊆ I` is open, so `derivWithin γ I s = deriv γ s` for every `s ∈ (a, b)` (hence almost everywhere on `[a, b]`), and absolute continuity ensures `γ` is differentiable almost everywhere on `[a, b]`. Every $C^1$ curve on an interval satisfies `ContDiffOn.absolutelyContinuousOnInterval`.
2. **Carrier / type — PASS:**
   Predicate `Prop` on `(L, c, u, γ, I)`. Although `I : Set ℝ` has type `Set ℝ`, the clause `Set.Icc a b ⊆ I` for all `a ≤ b` in `I` makes `I` order-connected (an interval, singleton, or empty) whenever `IsCalibratedOn` holds, as explicitly documented in `## Statement`.
3. **Well-defined independently of representatives — PASS:**
   Curves on $\mathbb{T}^n$ are represented by lifts `γ : ℝ → EuclideanSpace ℝ (Fin n)`. Since `[a, b] ⊆ I` and `γ` is absolutely continuous (hence continuous) on every `[a, b]` with `a ≤ b` in `I`, `γ` is continuous on the interval `I`, so any two continuous lifts of the same torus curve on `I` differ by a single constant lattice vector $k \in \mathbb{Z}^n$, which leaves `derivWithin γ I` unchanged and preserves `IsCalibratedOn` when `u` and `L (·, v)` are $\mathbb{Z}^n$-periodic.
4. **Characterizes what the source means — PASS:**
   Faithfully characterizes calibrated (locally AC) curves on an interval `I`: every $C^1$ calibrated curve of Tran Chapter 7 satisfies `IsCalibratedOn`, and any curve satisfying `IsCalibratedOn` is genuinely locally absolutely continuous on an interval `I` with integrable action and exact calibration identity matching `char`. `## Why it matters` also accurately states that action minimization holds when `u` is a Lipschitz subsolution of $H(x, Du) = c$ with convex $H$.
5. **Dependence on arbitrary choice / junk values — PASS:**
   No `Classical.choose` is used. Both Lean junk-value traps (`derivWithin = 0` at points of non-differentiability or gaps in `I`, and `∫ = 0` for non-integrable integrands) are excluded by `Set.Icc a b ⊆ I`, `AbsolutelyContinuousOnInterval γ a b`, and `IntervalIntegrable`.

## Vault note and mechanical `mfg.py coherence` check

- `vault/PDEBase/Control/Calibrated-Curve.md` matches `PDEBase.Control.IsCalibratedOn` item for item across all four clauses, explicitly notes interval containment and almost-everywhere differentiability, and aligns `## Why it matters` and `## Fidelity` with the revised definition.
- `python3 tools/mfg.py coherence` reports `coherence: 1517 notes, 0 problems` with zero mechanical warnings on `Calibrated-Curve`.
