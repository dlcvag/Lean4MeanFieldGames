# Fidelity audit: `Corrector-Examples-Cos-Potential`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Corrector-Examples-Cos-Potential.md`
- **Lean declarations:** `PDEBase.HamiltonJacobi.correctorPotentialCos`, `PDEBase.HamiltonJacobi.cosPrim`, `PDEBase.HamiltonJacobi.correctorEx2V1`, `PDEBase.HamiltonJacobi.correctorEx2V2`, `PDEBase.HamiltonJacobi.correctorEx3V1`, `PDEBase.HamiltonJacobi.correctorEx3V2` (`lean/PDEBase/Spec/HamiltonJacobi/CorrectorExamples.lean:32-57`)
- **Challenge:** none (specification definitions in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-periodic.tex`, Example 4.42 (`ex: nonuniqueness cell 2`, lines 2773–2822) and Example 4.43 (`ex: nonuniqueness cell 3`, lines 2827–2863)
- **Fingerprint:** `a4a31cadc0f5d35ec291a5086eaa3d7771b076aa1068048634a2d13729f8595a`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 4 (`chapter-periodic.tex`):
- **Example 4.42 (`ex: nonuniqueness cell 2`, lines 2773–2822):** In dimension $n = 1$, set $V(y) = 1 - \cos(4\pi y)$ (line 2780), which is $1$-periodic (and $\frac{1}{2}$-periodic) with $V(0) = V(1/2) = 0$ and $\int_0^1 V(x)\,dx = 1$. Its primitive is $\int_0^y V(x)\,dx = y - \frac{\sin(4\pi y)}{4\pi}$ (line 2803). Define $v_1(y) = \int_0^y V(x)\,dx$ for $y \in [0, 1/2]$ and $v_1(y) = -\int_0^y V(x)\,dx$ for $y \in [-1/2, 0]$, extended $1$-periodically to $\mathbb{R}$ (lines 2800–2808), and $v_2(y) = v_1(y + 1/2)$ (lines 2813–2816).
- **Example 4.43 (`ex: nonuniqueness cell 3`, lines 2827–2863):** For the same potential $V$ and $p \in (0, 1)$, choose $\bar y \in (1/2, 1)$ with $p = \int_0^{\bar y} V(y)\,dy - \int_{\bar y}^1 V(y)\,dy$. Define $v_1(y) = \int_0^y V(x)\,dx - p y$ for $y \in [0, \bar y]$ and $v_1(y) = -\int_0^y V(x)\,dx - p y$ for $y \in [\bar y - 1, 0]$, extended $1$-periodically to $\mathbb{R}$ (lines 2840–2850), and $v_2(y) = v_1(y + 1/2)$ (lines 2853–2857).

## Binder and hypothesis table

Every binder and parameter across all six definitions in `lean/PDEBase/Spec/HamiltonJacobi/CorrectorExamples.lean`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `correctorPotentialCos`: `(y : ℝ)` | `source` | Spatial variable $y \in \mathbb{R}$ of $V(y) = 1 - \cos(4\pi y)$ (line 2780). |
| `cosPrim`: `(y : ℝ)` | `source` | Upper limit $y \in \mathbb{R}$ of the primitive $\int_0^y V(x)\,dx = y - \sin(4\pi y)/(4\pi)$ (line 2803). |
| `correctorEx2V1`: `(y : ℝ)` | `source` | Spatial variable $y \in \mathbb{R}$ of $v_1$ in Example 4.42 (lines 2801–2807). |
| `correctorEx2V2`: `(y : ℝ)` | `source` | Spatial variable $y \in \mathbb{R}$ of $v_2(y) = v_1(y + 1/2)$ in Example 4.42 (line 2814). |
| `correctorEx3V1`: `(p ybar y : ℝ)` | `source` | Parameters $p$, $\bar y$ and spatial variable $y$ of $v_1$ in Example 4.43 (lines 2830, 2836, 2842–2848); constraints $p \in (0, 1)$, $\bar y \in (1/2, 1)$, and the balancing equation are hypotheses of the theorems rather than bundled into the definition. |
| `correctorEx3V2`: `(p ybar y : ℝ)` | `source` | Parameters $p$, $\bar y$ and spatial variable $y$ of $v_2(y) = v_1(y + 1/2)$ in Example 4.43 (line 2855). |

## Five definition verdicts

1. **Body — PASS:**
   - `correctorPotentialCos y = 1 - Real.cos (4 * Real.pi * y)` matches line 2780 verbatim.
   - `cosPrim y = y - Real.sin (4 * Real.pi * y) / (4 * Real.pi)` satisfies `cosPrim 0 = 0`, `(cosPrim)' = correctorPotentialCos`, and oddness `cosPrim (-y) = -cosPrim y`, matching $\int_0^y V(x)\,dx$ on line 2803 identically.
   - `correctorEx2V1 y = cosPrim (abs (Int.fract (y + 1 / 2) - 1 / 2))`: on $y \in [0, 1/2)$, `Int.fract (y + 1/2) - 1/2 = y`, giving `cosPrim y`; at $y = 1/2$, `Int.fract 1 - 1/2 = -1/2`, giving `cosPrim (1/2) = 1/2`; on $y \in [-1/2, 0)$, `Int.fract (y + 1/2) - 1/2 = y < 0`, giving `cosPrim (-y) = -cosPrim y`; and `Int.fract` ensures $1$-periodicity on all of $\mathbb{R}$. Exact match to lines 2800–2808.
   - `correctorEx2V2 y = correctorEx2V1 (y + 1 / 2)` matches line 2814 verbatim.
   - `correctorEx3V1 p ybar y`: sets $r = \operatorname{fract}(y - (\bar y - 1)) + (\bar y - 1) \in [\bar y - 1, \bar y)$ and returns `cosPrim r - p * r` for $r \ge 0$ and `-cosPrim r - p * r` for $r < 0$. On $[0, \bar y)$ (when $0 \in (\bar y - 1, \bar y)$) this equals $\int_0^y V - p y$; on $[\bar y - 1, 0)$ it equals $-\int_0^y V - p y$; it is $1$-periodic in $y$ for all $(p, \bar y)$; and at $y = \bar y$ (where $r = \bar y - 1 < 0$ for $\bar y < 1$), using `cosPrim (ybar - 1) = cosPrim ybar - 1`, it evaluates to $1 - \mathrm{cosPrim}(\bar y) - p\bar y + p$, which equals $\mathrm{cosPrim}(\bar y) - p\bar y$ under Tran's balancing condition $p = 2\,\mathrm{cosPrim}(\bar y) - 1$. Exact match to lines 2840–2850.
   - `correctorEx3V2 p ybar y = correctorEx3V1 p ybar (y + 1 / 2)` matches line 2855 verbatim.
2. **Carrier or type — PASS:** All six definitions are total real-valued functions (`ℝ → ℝ` for the first four and `ℝ → ℝ → ℝ → ℝ` for the last two), matching Tran's 1D setting. Leaving the Example 4.43 parameter constraints ($0 < p < 1$, $\bar y \in (1/2, 1)$, and $p = 2\,\mathrm{cosPrim}(\bar y) - 1$) unbundled in `correctorEx3V1` / `correctorEx3V2` is idiomatic and explicitly documented in Behaviour.
3. **Well-definedness independent of representatives — PASS:** Inputs are real numbers with no quotient classes or almost-everywhere representatives. Both `correctorEx2V1` and `correctorEx3V1` are $1$-periodic by construction via `Int.fract`, agree across $0$ from both branches, and under the balancing condition of Example 4.43 `correctorEx3V1` also matches at the period cut $\bar y \equiv \bar y - 1 \pmod 1$.
4. **Characterization vs mere consistency — PASS:** Each definition specifies the exact explicit closed-form function of Tran Examples 4.42 and 4.43 (not merely a consistent predicate). Note that the docstrings of `correctorEx3V1` and `correctorEx3V2` identify them as the solutions of Example 4.43, while the note's Behaviour section clearly states that continuity and the viscosity solution property hold under the theorem's hypotheses on $p$ and $\bar y$.
5. **Dependence on arbitrary choice — PASS:** Pure closed-form expressions using `Real.cos`, `Real.sin`, `Real.pi`, `Int.fract`, `abs`, elementary arithmetic, and a real inequality `0 ≤ r`. The only division is by $4\pi \neq 0$; no `Classical.choose`, `Classical.epsilon`, integral, `fderiv`, `sInf`, or `sSup` appears, and no junk values occur.

## Comparison checks

- **Source against note:** Faithful. Exact match to Tran (2021) Examples 4.42 and 4.43 (`chapter-periodic.tex`, lines 2773–2863), with transparent documentation of the closed-form primitive `cosPrim`, the `Int.fract` periodic extension, and the parameter conditions for Example 4.43. Minor metadata note: YAML front matter has `sources: []`, while Fidelity cites Tran (2021).
- **Note against Lean:** Exact match between `vault/PDEBase/HamiltonJacobi/Corrector-Examples-Cos-Potential.md` and `lean/PDEBase/Spec/HamiltonJacobi/CorrectorExamples.lean:32-57` across all six declarations.
- **Vacuity and junk values:** Every definition is explicit, total, and free of junk values (division by $4\pi > 0$ only).
- **Readability:** Clear, compact, and directly verifiable against Tran's formulas.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports no warnings or failures for `Corrector-Examples-Cos-Potential` and no zero-argument `Prop` definitions in its closure.
