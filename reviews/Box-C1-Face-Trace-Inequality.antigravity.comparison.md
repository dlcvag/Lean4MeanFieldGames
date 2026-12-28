# Fidelity Audit: `Box-C1-Face-Trace-Inequality`

Verdict: PASS

Rechecked on 15 December 2026; the statement is unchanged.

Rechecked on 8 December 2026 against the updated note and Lean statement after the earlier objection (`hp_top : p ≠ ⊤`) was resolved by dropping `hp_top` and extending the statement to `1 ≤ p ≤ ∞`.

## 1. Premises from the source (reconstructed before reading Lean)

**Sources listed:** Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.5, Theorem 1 (Trace Theorem, printed p. 272; standing assumption $1 \le p < \infty$ on p. 271); Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Chapter 9, Comment 7, Lemma 9.9 (printed p. 315; standing assumption $1 \le p < \infty$). Also tagged `project-lemma`.

- **Evans §5.5, Theorem 1 (p. 272):**
  - Standing assumption (p. 271): $1 \le p < \infty$.
  - Explicit premises: $U \subset \mathbb{R}^n$ is open and bounded with $C^1$ boundary $\partial U$.
  - Conclusion: There exists a bounded linear operator $T : W^{1,p}(U) \to L^p(\partial U)$ such that $Tu = u|_{\partial U}$ for $u \in W^{1,p}(U) \cap C(\bar U)$ and $\|Tu\|_{L^p(\partial U)} \le C\|u\|_{W^{1,p}(U)}$ with $C = C(p, U)$. (Step 1 of the proof establishes a local estimate for $u \in C^1(\bar U)$ near a flat boundary piece using a cutoff.)
- **Brezis Chapter 9, Comment 7, Lemma 9.9 (p. 315):**
  - Standing assumption: $1 \le p < \infty$.
  - Explicit premises: $\Omega = \mathbb{R}^N_+$, $u \in C_c^1(\mathbb{R}^N)$.
  - Conclusion: $\|u(\cdot, 0)\|_{L^p(\mathbb{R}^{N-1})} \le C\|u\|_{W^{1,p}(\Omega)}$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.Sobolev.box_c1_face_trace_le` uses only Mathlib types and predicates (no project-defined structures):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `ruled` | Dimension $n+1 \ge 1$ (with $n = 0$ giving 1D interval trace); stepping stone / project lemma (`plan.md` section 7, decided 22 November 2026). |
| `{a b : Fin (n + 1) → ℝ}` | `ruled` | Restricts the domain to a coordinate box $Q = \prod_j [a_j, b_j]$, allowed as a stepping stone / project lemma (`plan.md` section 7, decided 22 November 2026). |
| `(hab : a ≤ b)` | `ruled` | Ensures each side $[a_j, b_j]$ is nonempty ($a_j \le b_j$) in the coordinate-box stepping stone (`plan.md` section 7, decided 22 November 2026). |
| `(i : Fin (n + 1))` | `ruled` | Selects the normal coordinate direction in the box face-trace lemma (`plan.md` section 7, decided 22 November 2026). |
| `(hi : a i < b i)` | `ruled` | Ensures $\ell_i = b_i - a_i > 0$ so $\ell_i^{-1/p}$ is well defined (`plan.md` section 7, decided 22 November 2026). |
| `{p : ENNReal}` | `source` | Exponent $p \in [1, \infty]$ (extended to include $p = \infty$ per `plan.md` section 14 and `pending_decisions.md` R12). |
| `(hp : 1 ≤ p)` | `source` | Lower endpoint $p \ge 1$ (needed for the $L^p$ triangle inequality and Jensen's inequality; fails for $0 < p < 1$). |
| `{u : (Fin (n + 1) → ℝ) → ℝ}` | `source` | Real-valued function. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)` | `ruled` | Restricts from $W^{1,p}$ to $C^1$ in a neighborhood of $Q$, documented as a stepping stone in title, Statement, and Fidelity (`plan.md` section 7, decided 22 November 2026). |
| `{c : ℝ}` | `ruled` | Slice coordinate in $[a_i, b_i]$ (generalizes boundary faces $c = a_i, b_i$ to interior slices; `plan.md` section 7, decided 22 November 2026, and section 14). |
| `(hc : c ∈ Set.Icc (a i) (b i))` | `ruled` | Places the slice inside the box along coordinate $i$ (`plan.md` section 7, decided 22 November 2026). |

## 3. Constants and witnesses in the conclusion

The inequality has explicit constants $\ell_i^{-1/p}$ and $\ell_i^{1 - 1/p}$ depending only on the box thickness $\ell_i = b_i - a_i$ and the exponent $p$, matching the Statement. At $p = \infty$ (`p = ⊤`), `p.toReal⁻¹ = 0`, so `ENNReal.ofReal (b i - a i)⁻¹ ^ (0 : ℝ) = 1` and `ENNReal.ofReal (b i - a i) ^ (1 - 0) = ENNReal.ofReal (b i - a i)`, matching the endpoint specialization $\|y \mapsto u(\iota_i(c,y))\|_{L^\infty(Q_i)} \le \|u\|_{L^\infty(Q)} + \ell_i \|\partial_i u\|_{L^\infty(Q)}$.

## 4. Source against note

- The stepping-stone restriction (coordinate box $Q$, $C^1$ functions rather than $W^{1,p}$, explicit side-length constants) is clearly stated in the title, Statement, and Fidelity section.
- The earlier objection (unexplained exclusion of $p = \infty$ via `hp_top : p ≠ ⊤`) has been resolved: `hp_top` was removed and both the prose Statement and the Lean signature now cover $1 \le p \le \infty$, matching `plan.md` sections 7 and 14 and `pending_decisions.md` R12.

## 5. Note against Lean

The prose Statement and the Lean signature `AnalysisBase.Sobolev.box_c1_face_trace_le` (in both `Challenges/AnalysisBase/Sobolev/BoxTrace.lean` and `lean/AnalysisBase/Sobolev/BoxTrace.lean`) agree with each other: both require $a \le b$, $a_i < b_i$, $1 \le p \le \infty$, $u$ $C^1$ in a neighborhood of each point of $Q$, and $c \in [a_i, b_i]$, and give the exact same two-term estimate including its $p = \infty$ specialization.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $n = 0$, $a_0 = 0$, $b_0 = 1$, $p = 1$ or $p = \infty$, $u \equiv 1$, $c = 0$).
- **Junk values:** Ambient `ContDiffAt ℝ 1 u x` on all of `Set.Icc a b` ensures `fderiv ℝ u x` is genuine and continuous on the compact box, so all `eLpNorm` terms are finite and non-junk. At `p = ⊤`, `p.toReal⁻¹ = 0` gives the exact expected constants $1$ and $\ell_i$ rather than junk values.
- **Definitions:** Only standard Mathlib definitions are used.
- **Readability:** Clear mathematical statement.
- **Known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `Box-C1-Face-Trace-Inequality` / `box_c1_face_trace_le`.
