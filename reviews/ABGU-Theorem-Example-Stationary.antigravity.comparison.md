# Fidelity Audit: `ABGU-Theorem-Example-Stationary`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Example 2.5 (`ex:smooth_construction`), stationary instance at lines 791–808 (with $T = 1$, line 678).

- Closed ground instance (no free parameters):
  - $T = 1$,
  - $H(x, p) = \frac{p^2}{2} + \frac{1}{5}(8 - 3x)x$, $D_p H(x, p) = p$,
  - $m_0(x) = m_T(x) = \frac{8}{5} - \frac{6}{5}x$,
  - $\varphi(t, x) = \frac{1}{5}(8 - 3x)x$.
- Conclusions: $(H, D_p H)$ satisfies Assumption 1 (`assump:H`), $(m_0, m_T)$ satisfies Assumption 2 (`assump:positivity`), and $\varphi$ is a classical solution of Problem 2 (`associated problem`) with $\varphi_x > 0$.

## Binder and hypothesis table

Declaration audited: `RankingMFPChallenge.Theorems.example_stationary` (challenge `Challenges.Papers.AlmadehBakaryanGomesUcer2026.MainTheorems`, lines 293–297).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(no binders or hypotheses)` | source | Closed ground statement for the explicit stationary instance of Example 2.5 (`main.tex`, lines 678 and 791–808). |

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Constants and witnesses:** None (explicit ground assertion).
- **Truth verification:**
  1. `HypothesisH exampleH (fun _ p => p)`: `exampleH x p = p^2 / 2 + (8 - 3x)x / 5` is smooth, $\partial_p H = p$ is smooth, $H(x, p)/|p| = |p|/2 + (8 - 3x)x/(5|p|) \to +\infty$ as $|p| \to \infty$, and $D_{pp} H = 1 > 0$.
  2. `HypothesisData exampleDensity exampleDensity`: $m(x) = 8/5 - 6x/5$ is smooth, satisfies $m(x) \ge 2/5 > 0$ on $[0, 1]$, and $\int_0^1 (8/5 - 6x/5)\,dx = 8/5 - 3/5 = 1$.
  3. `IsClassicalPotential 1 exampleH exampleDensity exampleDensity (fun z => (8 - 3 * z.2) * z.2 / 5)`: $\varphi$ is smooth, $\varphi_x(t, x) = 8/5 - 6x/5 \ge 2/5 > 0$ on $[0, 1]^2$, $\varphi_t = 0$, $F_j[\varphi] = 0$, $F_m[\varphi](t, x) = -(8 - 3x)x/5$, so $(F_j)_t - (F_m)_x - \varphi_x = 0 - (-\varphi_x) - \varphi_x = 0$, and $\varphi^0(t, x) = \int_0^x m(y)\,dy = \varphi(t, x)$ everywhere on $\bar\Omega$.
- **Vacuity and junk values:** Non-vacuous (in fact this theorem serves as the explicit non-vacuity witness for `HypothesisH`, `HypothesisData`, and `IsClassicalPotential`); no junk values occur because $T = 1 > 0$, $\varphi_x \ge 2/5 > 0$, and all integrands and derivatives are polynomial.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Example-Stationary.md` matches the Lean signature in `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean` verbatim. (Note: the Fidelity section and "Point for the author" remark that this explicit instance was chosen by the formalizer; in fact this exact instance with $\Phi(x) = \frac{1}{5}(8 - 3x)x$ and $H(x, p) = \frac{p^2}{2} + \frac{1}{5}(8 - 3x)x$ is printed verbatim in `main.tex`, lines 791–808.)

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Theorem-Example-Stationary`.
