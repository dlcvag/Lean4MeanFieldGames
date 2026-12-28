Verdict: PASS

## 1. Source premises and quantifiers (reconstructed before reading note or Lean)

- **Evans (2010), *Partial Differential Equations*, 2nd ed., §5.6.2, Theorem 4 (Morrey's inequality, pp. 280–283):**
  - **Standing context:** Ambient Euclidean space $\mathbb{R}^n$ with integer dimension $n \ge 1$, Lebesgue measure, and Euclidean norm; $C^{0,\gamma}(\mathbb{R}^n)$ norm $\|u\|_{C^{0,\gamma}(\mathbb{R}^n)} = \sup_{x \in \mathbb{R}^n} |u(x)| + \sup_{x \ne y} \frac{|u(x) - u(y)|}{|x - y|^\gamma}$.
  - **Premises and quantifiers:** Assume $n < p \le \infty$ (with Step 1 of the proof on pp. 280–283 proving the finite-$p$ estimates for $n < p < \infty$ and $u \in C^1(\mathbb{R}^n)$). Set $\gamma = 1 - n/p$. Then there exists a constant $C$ depending only on $p$ and $n$ such that for all $u \in C^1(\mathbb{R}^n) \cap W^{1,p}(\mathbb{R}^n)$:
    1. Uniform bound (eq. (23), p. 282): $\sup_{x \in \mathbb{R}^n} |u(x)| \le C \|u\|_{W^{1,p}(\mathbb{R}^n)}$ (sum/combination of $\|u\|_{L^p(\mathbb{R}^n)}$ and $\|Du\|_{L^p(\mathbb{R}^n)}$).
    2. Hölder oscillation bound (p. 283): $|u(x) - u(y)| \le C |x - y|^{1 - n/p} \|Du\|_{L^p(\mathbb{R}^n)}$ for all $x, y \in \mathbb{R}^n$.
- **Evans & Gariepy (2015), *Measure Theory and Fine Properties of Functions*, Revised ed., §4.5.3, Theorem 4.10 (p. 167):**
  - **Standing context:** $\mathbb{R}^n$ ($n \ge 1$) with Lebesgue measure.
  - **Premises and quantifiers:** Assume $n < p < \infty$. In Step 1 ($u \in C^1(\mathbb{R}^n)$), there exists $C = C(n, p)$ such that $|u(y) - u(x)| \le C r^{1 - n/p} \left(\int_{B(x, 2r)} |Du|^p\,dz\right)^{1/p}$ for all $x, y \in \mathbb{R}^n$ with $r = |x - y|$, yielding global oscillation control by $\|Du\|_{L^p(\mathbb{R}^n)}$.

## 2. Binder and hypothesis classification

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{R}^n$ (omitting $n \ge 1$ includes the valid $n = 0$ singleton case without adding any hypothesis). |
| `{p : ℝ≥0∞}` | `source` | Exponent $p$, typed in $\mathbb{R}_{\ge 0}^\infty$ to interface with `MeasureTheory.eLpNorm`. |
| `(hp : (n : ℝ≥0∞) < p)` | `source` | Supercritical exponent condition $n < p$ in both Evans (§5.6.2, Theorem 4) and Evans–Gariepy (§4.5.3, Theorem 4.10). |
| `(hp_top : p ≠ ⊤)` | `source` | Finite exponent condition $p < \infty$ in Evans–Gariepy (§4.5.3, Theorem 4.10) and Step 1 of the proof of Evans (§5.6.2, Theorem 4); also prevents `p.toReal = 0` division-by-zero junk in `γ := 1 - (n : ℝ) / p.toReal`. |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Function $u : \mathbb{R}^n \to \mathbb{R}$ universally quantified inside the bound. |
| `ContDiff ℝ 1 u` | `source` | Smoothness assumption $u \in C^1(\mathbb{R}^n)$ in Evans (§5.6.2, Theorem 4) and Step 1 of Evans–Gariepy (§4.5.3, Theorem 4.10). |
| `(x y : EuclideanSpace ℝ (Fin n))` | `source` | Arbitrary points $x, y \in \mathbb{R}^n$ in the Hölder oscillation bound. |

No project-defined structures or bundles appear in the statement.

## 3. Source against note and note against Lean

- **Source against note:**
  - The note states both the homogeneous Hölder oscillation bound $|u(x) - u(y)| \le C \|x - y\|^\gamma \|Du\|_{L^p(\mathbb{R}^n)}$ and the global uniform bound $\sup_{x \in \mathbb{R}^n} |u(x)| \le C (\|u\|_{L^p(\mathbb{R}^n)} + \|Du\|_{L^p(\mathbb{R}^n)})$ for $n \ge 0$, $n < p < \infty$, $\gamma = 1 - n/p$, and $u \in C^1(\mathbb{R}^n)$, using a single constant $C(n, p) > 0$.
  - Rather than restricting to $u \in W^{1,p}(\mathbb{R}^n)$ up front, both inequalities are stated in $[0, \infty]$ without finiteness hypotheses on $\|u\|_{L^p}$ or $\|Du\|_{L^p}$: when $\|Du\|_{L^p} < \infty$ this immediately gives finite Hölder continuity (even if $\|u\|_{L^p} = \infty$, e.g., nonzero constants for $n \ge 1$), and when both are finite it gives the classical $C^{0,\gamma}$ Sobolev bound of Evans Theorem 4.
  - The `Fidelity` section accurately documents the restriction to finite $p$ relative to Evans's $n < p \le \infty$ (matching Evans–Gariepy Theorem 4.10 and `plan.md` §14's rule when $p = \infty$ uses a separate argument), the separation of the two estimates, and the inclusion of $n = 0$ (where $0 < p < \infty$ and $\gamma = 1$).
- **Note against Lean:**
  - Under `hp : (n : ℝ≥0∞) < p` and `hp_top : p ≠ ⊤`, `p` corresponds bijectively to the real number `p.toReal` satisfying `(n : ℝ) < p.toReal` (hence `0 < p.toReal` and `p ≠ 0`).
  - `γ := 1 - (n : ℝ) / p.toReal` satisfies $0 < \gamma \le 1$.
  - `‖u x - u y‖ₑ` is `ENNReal.ofReal |u x - u y|`. At $x = y$, `‖x - y‖ₑ ^ γ = 0 ^ γ = 0` since $\gamma > 0$, so `ENNReal.ofReal C * 0 * eLpNorm (fderiv ℝ u) p volume = 0`, matching the note's explicit convention $0 \cdot \infty = 0$ in $[0, \infty]$.
  - `⨆ x : EuclideanSpace ℝ (Fin n), ‖u x‖ₑ` is the extended supremum in the complete lattice `ℝ≥0∞`, matching $\sup_{x \in \mathbb{R}^n} |u(x)| \in [0, \infty]$.
  - At $n = 0$, `EuclideanSpace ℝ (Fin 0)` is a singleton with `volume univ = 1`, `‖u x - u y‖ₑ = 0`, and `‖u x‖ₑ = eLpNorm u p volume`, so both bounds hold for all $0 < p < \infty$.
- **Constant dependencies:**
  - `∃ C : ℝ, 0 < C ∧ ∀ {u}, ...` binds `C` outside `u`, `ContDiff ℝ 1 u`, and `x, y`, depending only on `n` and `p`, matching $C = C(n, p) > 0$ in both sources.

## 4. Vacuity, junk values, definitions, readability, weak targets, and traps

- **Vacuity:** Non-vacuous; for $n = 1$, $p = 2$, and a nonzero smooth compactly supported bump function $u \in C_c^\infty(\mathbb{R})$, all hypotheses hold and all norms/suprema on both sides are finite and strictly positive.
- **Junk values:**
  - `fderiv ℝ u`: guarded by `ContDiff ℝ 1 u`, so `u` is differentiable everywhere and `fderiv` never takes its `0` fallback.
  - Division in `γ := 1 - (n : ℝ) / p.toReal`: guarded by `(n : ℝ≥0∞) < p` and `p ≠ ⊤`, which imply `0 < p.toReal`, avoiding `/ 0 = 0` and `⊤.toReal = 0`.
  - `eLpNorm`: `p ≠ 0` and `p ≠ ⊤`, and both `u` and `fderiv ℝ u` are continuous (hence `AEStronglyMeasurable`) under `ContDiff ℝ 1 u`, so `eLpNorm` equals the genuine $L^p$ integral expression in $[0, \infty]$.
  - Supremum `⨆`: taken in `ℝ≥0∞` (a `CompleteLinearOrder`), avoiding `ℝ`'s `sSup = 0` fallback on unbounded sets.
  - `ENNReal.ofReal C`: guarded by `0 < C`, avoiding negative-to-zero clamping.
- **Definitions and challenge match:** Uses only standard Mathlib definitions on `EuclideanSpace ℝ (Fin n)` (`plan.md` §14). The signature in `lean/AnalysisBase/Sobolev/MorreyC1.lean` matches `Challenges/AnalysisBase/Sobolev/MorreyC1.lean` verbatim.
- **Readability, weak targets, and known traps:** Readable standard PDE statement; proves both parts of the classical smooth Morrey inequality rather than a weakened surrogate; none of the restricted-compact-support, $(L^\infty)^*$, vector-valued, or $L^1$ weak-compactness traps apply.

## 5. Mechanical checks

- `mfg.py coherence`: 0 warnings or problems on `Morrey-Inequality-C1` (no zero-argument `Prop` definitions in closure).
