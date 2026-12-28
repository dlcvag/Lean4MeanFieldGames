Verdict: PASS

## 1. Source premises and quantifiers (reconstructed before reading note or Lean)

- **Evans (2010), *Partial Differential Equations*, 2nd ed., §5.6.2, proof of Theorem 4 (Morrey's inequality), Claim / eq. (21) (p. 281):**
  - **Standing context:** Ambient Euclidean space $\mathbb{R}^n$ ($n \ge 1$) with Lebesgue measure; $\fint_{B(x, r)} f(y)\,dy = \frac{1}{|B(x, r)|}\int_{B(x, r)} f(y)\,dy$.
  - **Premises and quantifiers:** There exists a dimensional constant $C = C(n) > 0$ such that for all $x \in \mathbb{R}^n$, all $r > 0$, and all $u \in C^1(\mathbb{R}^n)$ (using only $C^1$ regularity on $\overline{B(x, r)}$ along segments from $x$),
    $$\fint_{B(x, r)} |u(y) - u(x)|\,dy \le C \int_{B(x, r)} \frac{|Du(y)|}{|y - x|^{n - 1}}\,dy.$$
- **Evans & Gariepy (2015), *Measure Theory and Fine Properties of Functions*, Revised ed., §4.5.2, Lemma 4.1 (p. 164):**
  - **Standing context:** $\mathbb{R}^n$ ($n \ge 1$) with Lebesgue measure.
  - **Premises and quantifiers:** For $u \in C^1(\mathbb{R}^n)$ (or $C^1$ on $\overline{B(x, r)}$), $x \in \mathbb{R}^n$, $r > 0$, $1 \le p < \infty$, and $z \in B(x, r)$, the oscillation integral of $|u(y) - u(z)|^p$ over $B(x, r)$ is bounded by $C(n, p) r^{n + p - 1} \int_{B(x, r)} |Du(y)|^p |y - z|^{1 - n}\,dy$; specializing to $p = 1$ and $z = x$ and dividing by $|B(x, r)| = \omega_n r^n$ yields a constant $C = C(n) > 0$ independent of $x, r, u$ such that
    $$\frac{1}{|B(x, r)|}\int_{B(x, r)} |u(y) - u(x)|\,dy \le C \int_{B(x, r)} |Du(y)|\,|y - x|^{1 - n}\,dy.$$

## 2. Binder and hypothesis classification

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `(n : ℕ)` | `source` | Dimension $n$ of $\mathbb{R}^n$ (omitting $n \ge 1$ includes the valid $n = 0$ singleton case without adding any hypothesis). |
| `(x : EuclideanSpace ℝ (Fin n))` | `source` | Ball center $x \in \mathbb{R}^n$. |
| `{r : ℝ}` | `source` | Ball radius $r \in \mathbb{R}$. |
| `0 < r` | `source` | Positivity of the radius $r > 0$. |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Function $u : \mathbb{R}^n \to \mathbb{R}$. |
| `(∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y)` | `source` | Local $C^1$ regularity in a neighborhood of $\overline{B}(x, r)$ (weaker than global $C^1(\mathbb{R}^n)$ in Evans eq. (21) and Evans–Gariepy Lemma 4.1, and stated explicitly in the note). |

No project-defined structures or bundles appear in the statement.

## 3. Source against note and note against Lean

- **Source against note:**
  - The note states the averaged Riesz-potential estimate of Evans (§5.6.2, eq. (21), p. 281) and the $p = 1$, center-point specialization of Evans–Gariepy (§4.5.2, Lemma 4.1, p. 164), weakening global $C^1(\mathbb{R}^n)$ to $C^1$ in a neighborhood of each point of $\overline{B}(x, r)$ and including $n = 0$.
  - The `Fidelity` section accurately explains both sources, the $p = 1$ / center specialization relative to Evans–Gariepy Lemma 4.1, the local $C^1$ regularity, and the $n = 0$ case.
- **Note against Lean:**
  - `⨍ y in Metric.ball x r, |u y - u x|` is Mathlib's set average $\frac{1}{|B(x, r)|}\int_{B(x, r)} |u(y) - u(x)|\,dy$.
  - `‖fderiv ℝ u y‖ * ‖y - x‖ ^ (1 - (n : ℝ))` matches $\|Du(y)\|\,\|y - x\|^{1 - n}$. At $y = x$, `‖y - x‖ = 0`, and Mathlib's `Real.rpow` gives `0 ^ 0 = 1` when $n = 1$ and `0 ^ (1 - n) = 0` when $n = 0$ (`0 ^ 1 = 0`) or $n \ge 2$ (`0 ^ k = 0` for $k \ne 0$), matching the note's exact statement ("interpreted as $1$ if $n = 1$ and as $0$ otherwise") and lying on a Lebesgue null set for all $n \ge 1$.
  - At $n = 0$, `EuclideanSpace ℝ (Fin 0)` is a singleton, so $|u(y) - u(x)| = 0$ and $\|y - x\|^{1 - 0} = 0^1 = 0$, making both integrals $0$.
- **Constant dependencies:**
  - `(n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (x : ...) {r : ℝ}, 0 < r → ∀ {u : ...}, ...` binds `C` depending only on `n`, independent of `x`, `r`, and `u`, matching $C = C(n) > 0$.

## 4. Vacuity, junk values, definitions, readability, weak targets, and traps

- **Vacuity:** Non-vacuous; for $n = 1$, $x = 0$, $r = 1$, and $u(y) = y_0$, all hypotheses hold, LHS is $\frac{1}{2}\int_{-1}^1 |y|\,dy = \frac{1}{2} > 0$, and RHS is $C \int_{-1}^1 1\,dy = 2C > 0$.
- **Junk values:**
  - `⨍` on LHS: `0 < r` ensures `0 < volume (ball x r) < ⊤`, so `volume.real (ball x r) > 0` (no division by zero), and `u` is continuous on the compact `closedBall x r`, so `y ↦ |u y - u x|` is Bochner integrable on `ball x r` (no `0` fallback integral).
  - `fderiv ℝ u y`: for every `y ∈ ball x r ⊆ closedBall x r`, `ContDiffAt ℝ 1 u y` gives `DifferentiableAt ℝ u y` (no `0` fallback derivative).
  - Bochner integral `∫` on RHS: CRITICAL CHECK — for $n = 0$, the integrand is identically $0$ (integrable); for $n \ge 1$, `ContDiffAt ℝ 1 u` on compact `closedBall x r` makes `y ↦ ‖fderiv ℝ u y‖` continuous and bounded on `closedBall x r`, while the Riesz kernel `‖y - x‖ ^ (1 - n)` has exponent $1 - n > -n$ and is therefore locally integrable on `ball x r` (polar integral $n \omega_n r < \infty$). Hence the product is always Bochner integrable on `Metric.ball x r`, and `∫` never evaluates to its `0` non-integrable fallback!
- **Definitions and challenge match:** Uses only standard Mathlib definitions on `EuclideanSpace ℝ (Fin n)`. Signature in `lean/AnalysisBase/Sobolev/MorreyC1.lean` matches `Challenges/AnalysisBase/Sobolev/MorreyC1.lean` verbatim.
- **Readability, weak targets, and known traps:** Clear classical Riesz-potential oscillation bound; none of the known traps apply.

## 5. Mechanical checks

- `mfg.py coherence`: 0 warnings or problems on `Ball-Average-Potential-Estimate-C1` (no zero-argument `Prop` definitions in closure).
