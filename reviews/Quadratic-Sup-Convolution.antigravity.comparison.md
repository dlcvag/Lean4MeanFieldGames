# Fidelity audit: `Quadratic-Sup-Convolution`

Rechecked and revised on 15 December 2026 against fingerprint `e558bc089b14d5d9222b1398dd29442a32ae7c8448d57fa78ce0b0eac8304b6e` (since prior audit commit `02240a77`): the Lean declarations in `lean/AnalysisBase/Spec/Convex/QuadraticSupConvolution.lean` are unchanged, while `vault/AnalysisBase/Convex/Quadratic-Sup-Convolution.md` improved `## Statement`, `## Behaviour`, and `## Fidelity` to state the exact totalized conventions (`S_x`, `I_x`, one-sided boundedness, fallback `0`, $\varepsilon = 0$, $\varepsilon < 0$, $n = 0$, and the unconditional duality identity $u_\varepsilon = -(-u)^\varepsilon$), resolving the earlier precision note. All binder classifications and all five definition verdicts hold.

- **Note:** `vault/AnalysisBase/Convex/Quadratic-Sup-Convolution.md`
- **Lean declarations (2):**
  - `AnalysisBase.Convex.quadraticSupConvolution` (`lean/AnalysisBase/Spec/Convex/QuadraticSupConvolution.lean:30–32`)
  - `AnalysisBase.Convex.quadraticInfConvolution` (`lean/AnalysisBase/Spec/Convex/QuadraticSupConvolution.lean:37–39`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `e558bc089b14d5d9222b1398dd29442a32ae7c8448d57fa78ce0b0eac8304b6e`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix F (`literature/books/Tran2021/appendix-sup-convolution.tex`), Definition F.1 (lines 22–35) and duality relation (lines 39–42).
- **Auditor:** `antigravity` (`antigravity-audit-1`), 2026-12-15.

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-sup-convolution.tex` (lines 22–42):
- **Definition F.1:** Let $u : \mathbb{R}^n \to \mathbb{R}$ be a bounded function and $\varepsilon > 0$. The *sup-convolution* $u^\varepsilon : \mathbb{R}^n \to \mathbb{R}$ and *inf-convolution* $u_\varepsilon : \mathbb{R}^n \to \mathbb{R}$ are defined for $x \in \mathbb{R}^n$ by
  $$u^\varepsilon(x) = \sup_{y \in \mathbb{R}^n} \left( u(y) - \frac{\lvert y - x \rvert^2}{2\varepsilon} \right), \qquad u_\varepsilon(x) = \inf_{y \in \mathbb{R}^n} \left( u(y) + \frac{\lvert y - x \rvert^2}{2\varepsilon} \right).$$
- Duality (lines 39–42): $u_\varepsilon(x) = -(-u)^\varepsilon(x)$.

## Binder and hypothesis audit

Every binder of `AnalysisBase.Convex.quadraticSupConvolution` and `AnalysisBase.Convex.quadraticInfConvolution` (`lean/AnalysisBase/Spec/Convex/QuadraticSupConvolution.lean:30–39`) is listed below (neither uses a bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
|---|---|---|---|
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (explicit Euclidean setting; includes $n = 0$, where both operations return $u(0)$ for every $\varepsilon$). |
| `ε` | `(ε : ℝ)` | source | Regularization parameter $\varepsilon$ of Definition F.1; the source requires $\varepsilon > 0$, kept outside the total definition and disclosed completely in `## Statement`, `## Behaviour`, and `## Fidelity`. |
| `u` | `(u : EuclideanSpace ℝ (Fin n) → ℝ)` | source | Function $u : \mathbb{R}^n \to \mathbb{R}$ of Definition F.1; boundedness is kept outside the total definition and disclosed completely in `## Statement`, `## Behaviour`, and `## Fidelity`. |
| `x` | `(x : EuclideanSpace ℝ (Fin n))` | source | Evaluation point $x \in \mathbb{R}^n$. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `quadraticSupConvolution ε u x := ⨆ y : EuclideanSpace ℝ (Fin n), (u y - ‖y - x‖ ^ 2 / (2 * ε))` and `quadraticInfConvolution ε u x := ⨅ y : EuclideanSpace ℝ (Fin n), (u y + ‖y - x‖ ^ 2 / (2 * ε))` match Definition F.1 verbatim on its intended domain ($\varepsilon > 0$, $u$ bounded) and match the exact totalized description in `## Statement`.
2. **Carrier / type — PASS:**
   - Uses `EuclideanSpace ℝ (Fin n)` (`plan.md` section 14) and total real-valued `⨆` / `⨅`, matching `## Statement` and leaving $\varepsilon > 0$ and boundedness of $u$ to the theorems.
3. **Well-defined independently of representatives — PASS:**
   - Direct canonical formulas on `EuclideanSpace ℝ (Fin n)`; no quotient or representative choice is involved.
4. **Characterizes what the source means — PASS:**
   - For bounded $u$ ($\lvert u(y) \rvert \le M$) and $\varepsilon > 0$, `EuclideanSpace ℝ (Fin n)` is nonempty for every $n \in \mathbb{N}$, $S_x$ is bounded above by $\sup u \le M$ (reaching $u(x) \ge -M$ at $y = x$), and $I_x$ is bounded below by $\inf u \ge -M$ (reaching $u(x) \le M$ at $y = x$). Hence both `⨆` and `⨅` are genuine finite real suprema/infima satisfying $u_\varepsilon = -(-u)^\varepsilon$ and agreeing with the extended-real infimal convolution (`coe_quadraticInfConvolution_eq_infConvolution`).
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose`, derivatives, or integrals appear. Outside Tran's intended domain ($\varepsilon > 0$ and $u$ bounded), the totalized conventions (`a / 0 = 0` at $\varepsilon = 0$, reversed quadratic penalty at $\varepsilon < 0$, and `ciSup` / `ciInf` returning `0` precisely when $S_x$ is unbounded above or $I_x$ is unbounded below) are stated explicitly and accurately in `## Statement`, `## Behaviour`, and `## Fidelity`, and every theorem except the unconditionally valid duality $u_\varepsilon = -(-u)^\varepsilon$ assumes $\varepsilon > 0$ and boundedness of $u$.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Total formulas matching Definition F.1 on all bounded functions with $\varepsilon > 0$ (e.g., $u \equiv c$ gives $u^\varepsilon = u_\varepsilon = c$; nonconstant bounded $u$ yields genuine semiconvex/semiconcave regularizations).
- **Docstrings and note prose:** Both docstrings (`lean/AnalysisBase/Spec/Convex/QuadraticSupConvolution.lean:27–36`) and the revised `vault/AnalysisBase/Convex/Quadratic-Sup-Convolution.md` (including the $u(y) = y$, $u(y) = y^4$, $\varepsilon < 0$, $\varepsilon = 0$, $n = 0$, and unconditional duality details) are mathematically exact.
- **Mechanical `mfg.py coherence` check:** `python3 tools/mfg.py coherence` reports `1561 notes, 0 problems` with zero mechanical warnings.
