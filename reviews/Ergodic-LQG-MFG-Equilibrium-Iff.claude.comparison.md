# Claude audit: Ergodic-LQG-MFG-Equilibrium-Iff

Auditor: claude (anthropic), worker claude-audit-a, 5 December 2026. Fingerprint
6c4bbb158d4f6d76de6b941e15b3448e6d609e80ec59537b9a4e3534455aa64e.

## Premises first (written from the sources before reading the Lean or the challenge)

Sources checked: Bardi (2012), `literature/papers/Bardi2012/Bardi2012.pdf` (HAL version), Section 4;
Bardi and Priuli, arXiv:1401.1421, `literature/papers/BardiPriuli2014/arXiv-1401.1421.pdf`, Section 5.

- Bardi, system (28), state in $\mathbb R$: $-\nu v_{xx} + v_x^2/(2R) - Axv_x + \lambda = V[m](x)$,
  $-\nu m_{xx} - (m(v_x/R - Ax))_x = 0$, $\min(v - RAx^2/2) = 0$, $\int m = 1$, $m>0$, with
  $V[m](x) = q(x-h)^2 + \beta(x-h)\int(y-r)\,dm + \gamma(\int(y-r)\,dm)^2 + \eta\int(y-r)^2dm$ (27).
  Constants $\nu, R > 0$, $A, q, \beta, \gamma, \eta, h, r \in \mathbb R$.
- Theorem 4.1 i) (printed p. 11): if $2q + RA^2 > 0$ and $2q + RA^2 \ne -\beta$ (29), then (28) has
  exactly one solution of the quadratic-Gaussian form (30), $v = (x-\mu)^2/(2s) + RAx^2/2$,
  $m = (2\pi s\nu R)^{-1/2}\exp(-(x-\mu)^2/(2s\nu R))$, with $s = (2qR + R^2A^2)^{-1/2}$,
  $\mu = (2qh + r\beta)/(\beta + 2q + RA^2)$ and $\lambda$ as in (32). The proof equates the
  coefficients of $x^2$, $x$ and $1$.
- Remark 4.2 (printed p. 12): if $\beta = -2q - RA^2$, there is no solution of the form (30) when
  $2qh \ne -\beta r$, and a continuum (one for every $\mu \in \mathbb R$) when $2qh = -\beta r$.
- Bardi–Priuli, Theorem 3(i) (printed p. 21): in $\mathbb R^d$ with matrix coefficients satisfying
  (45) ($\nu, R, \hat Q$ symmetric positive definite), (44) has solutions of the form (46) (quadratic
  $v$, Gaussian $m \sim N(\mu, \Sigma^{-1})$) iff (E$_\infty$); $\Sigma$ is the unique positive
  definite solution of the Riccati equation (48), $\mu$ solves (49); uniqueness among them iff
  (U$_\infty$) ($B_\infty$ of (51) invertible).
- Quantifiers: all coefficients fixed first; the classification is over the parameters $(s,\mu,\lambda)$
  of the Gaussian-quadratic family.

## Source against note

Dictionary (checked by hand, as in the note): $A = 0$, $R = 1$, $h = r = x_0$, $q_{\rm B} = (q+\kappa)/2$,
$\beta = -\kappa$, $\gamma = \kappa/2$, $\eta = 0$. Indeed
$\tfrac q2|x-x_0|^2 + \tfrac\kappa2|x-\bar m|^2 = \tfrac{q+\kappa}2|x-x_0|^2 - \kappa\langle x-x_0, \bar m - x_0\rangle
+ \tfrac\kappa2|\bar m - x_0|^2$. Then (29) reads $q+\kappa>0$, $q\ne0$; $p = 1/s = \sqrt{q+\kappa}$;
Bardi's $m$ has variance $s\nu = \nu/p$, matching the note's $m$ with mass normalisation
$(p/(2\pi\nu))^{d/2}$; $\mu = ((q+\kappa)x_0 - \kappa x_0)/q = x_0$; and $\lambda = \nu/s = \nu p$ ($d = 1$).
Remark 4.2's excluded case is $q = 0$, where $2q_{\rm B}h = -\beta r$ always holds, giving a continuum of
centres. The note's family $u = \tfrac p2|x-c|^2$, $m \propto e^{-p|x-c|^2/(2\nu)}$ is exactly Bardi's
(30) (A = 0, R = 1), isotropically in $\mathbb R^d$ as in BP's (46) with $\Sigma = (p/\nu)I$.

Independent check of the equivalence. $\int m = 1$ and $\int m(y)y\,dy = c$ for every $p, \nu > 0$.
The HJ equation becomes $-\nu p d + \tfrac{p^2}2|x-c|^2 + \lambda = \tfrac q2|x-x_0|^2 + \tfrac\kappa2|x-c|^2$
for all $x$. With $d\ge1$, the quadratic part gives $p^2 = q+\kappa$, so $q+\kappa>0$ and
$p = \sqrt{q+\kappa}$ (as $p>0$); the linear part gives $p^2 c = qx_0 + \kappa c$, i.e. $q(c-x_0) = 0$;
the constant gives $\lambda = \nu p d + \tfrac q2(|x_0|^2 - |c|^2) = \nu p d$ since $qc = qx_0$.
Conversely these conditions make the identity hold. The Fokker–Planck equation holds automatically for
this family ($\nu\nabla m + m\nabla u = 0$), and $\min u = 0$ (Bardi's normalisation) holds since
$u(c) = 0$, so restricting the left side to the HJ equation loses nothing, as the note says.

The note is a restricted case of the sources (isotropic coefficients, $A = 0$, $R = 1$, $h = r$,
$\eta = 0$), and it says so: its Statement writes out the specific equation, and its Fidelity
section says Bardi–Priuli have matrix coefficients and that the theorem specializes to the isotropic
scalar-parameter case, with the dictionary. It combines Theorem 4.1 i), Remark 4.2 and the
nonexistence for $q+\kappa\le0$ (immediate from the $x^2$ coefficient in Bardi's proof). Citations
checked at the stated places.

## Note against Lean

Lean statement and challenge `Challenges.MFG.LinearQuadratic.StationaryIsotropic` agree verbatim; the
note's Statement matches them. $\Delta u$ is `trace (fderiv (gradient u) x)`, correct since $u$ is
smooth; the mean is a genuine Bochner integral ($m$ and $y\mapsto m(y)y$ are integrable for $p,\nu>0$);
the volume on `EuclideanSpace ℝ (Fin d)` is Lebesgue measure, so $\mu$ normalises $m$.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | source | dimension, Bardi–Priuli's $d$ |
| `hd : 0 < d` | standing | $d \ge 1$; needed (at $d=0$ the equivalence fails) |
| `ν : ℝ` | source | diffusion coefficient |
| `hν : 0 < ν` | source | (45), $\nu$ positive definite |
| `q κ : ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas") | isotropic scalar cost coefficients, disclosed specialization via the dictionary |
| `x₀ : EuclideanSpace ℝ (Fin d)` | source | reference position $h = r = x_0$ (restriction disclosed) |
| `p : ℝ` | source | parameter $1/s$ of the family (30)/(46) |
| `hp : 0 < p` | source | $s > 0$, $\Sigma$ positive definite in (46) |
| `c : EuclideanSpace ℝ (Fin d)` | source | the Gaussian's mean $\mu$ |
| `lam : ℝ` | source | ergodic constant $\lambda$ |
| `μ`, `u`, `m` (let-bound ansatz) | source | Bardi's (30) with $A=0$, $R=1$, isotropic |
| HJ equation `∀ x, …` | source | first equation of (28)/(44) with $V[m]$ by the dictionary |
| conclusion `0 < q + κ ∧ p = √(q + κ) ∧ q • (c - x₀) = 0 ∧ lam = ν * d * p` | source | (29) first part, (31), Remark 4.2's dichotomy, (32) |

No binder is in excess.

**Constants and witnesses.** None existential; the conclusion is an explicit characterization.
**Vacuity.** Both sides satisfiable (e.g. $q = \kappa = 1$, $p = \sqrt2$, $c = x_0$, $\lambda = \nu d\sqrt2$);
both sides false for $q + \kappa \le 0$. **Junk values.** None: `rpow` base positive, `Real.sqrt` of a
positive argument where it matters, `fderiv` of smooth functions, integrals of integrable functions.
**Mechanical warnings.** `mfg.py coherence` prints none for this statement.

Verdict: PASS
