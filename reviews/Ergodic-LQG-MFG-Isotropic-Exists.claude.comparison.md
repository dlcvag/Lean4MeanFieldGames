# Claude audit: Ergodic-LQG-MFG-Isotropic-Exists

Auditor: claude (anthropic), worker claude-audit-a, 5 December 2026. Fingerprint
8b80b6f4dbf2877c765e695f2502595bd46dc16d2865d1925a62323f73e151db.

## Premises first (written from the sources before reading the Lean or the challenge)

Sources checked: Bardi (2012), `literature/papers/Bardi2012/Bardi2012.pdf` (HAL version), Section 4;
Bardi and Priuli, arXiv:1401.1421, `literature/papers/BardiPriuli2014/arXiv-1401.1421.pdf`, Section 5.

- Bardi, system (28), state in $\mathbb R$: $-\nu v_{xx} + v_x^2/(2R) - Axv_x + \lambda = V[m](x)$,
  $-\nu m_{xx} - (m(v_x/R - Ax))_x = 0$, $\min(v - RAx^2/2) = 0$, $\int m = 1$, $m>0$, with $V$ as in
  (27): $q(x-h)^2 + \beta(x-h)\int(y-r)\,dm + \gamma(\int(y-r)\,dm)^2 + \eta\int(y-r)^2dm$.
  Constants $\nu, R > 0$, the others real.
- Theorem 4.1 i) (printed p. 11): under (29), $2q+RA^2>0$ and $2q+RA^2\ne-\beta$, (28) has exactly one
  solution of the form (30), $v = (x-\mu)^2/(2s) + RAx^2/2$, $m = (2\pi s\nu R)^{-1/2}e^{-(x-\mu)^2/(2s\nu R)}$,
  with $s, \mu, \lambda$ given by (31)–(32). Remark 4.2: when $2q+RA^2 = -\beta$ and $2qh = -\beta r$,
  every $\mu$ gives a solution (30).
- Bardi–Priuli, Theorem 3(i) (printed p. 21): in $\mathbb R^d$, under (45), solutions of the form (46)
  exist iff (E$_\infty$); $\Sigma$ solves the Riccati equation (48) and $\mu$ solves (49).
- Quantifiers: coefficients fixed first; the conclusion exhibits an explicit triple $(v, m, \lambda)$.

## Source against note

Dictionary (checked by hand): $A = 0$, $R = 1$, $h = r = x_0$, $q_{\rm B} = (q+\kappa)/2$,
$\beta = -\kappa$, $\gamma = \kappa/2$, $\eta = 0$, since
$\tfrac q2|x-x_0|^2 + \tfrac\kappa2|x-\bar m|^2 = \tfrac{q+\kappa}2|x-x_0|^2 - \kappa\langle x-x_0, \bar m - x_0\rangle
+ \tfrac\kappa2|\bar m - x_0|^2$. Then $2q_{\rm B} > 0$ is $q+\kappa>0$; $s = (q+\kappa)^{-1/2} = 1/p$;
$\mu = x_0$ when $q\ne0$ (Theorem 4.1 i)), and $\mu = x_0$ is one of the continuum when $q = 0$
(Remark 4.2, since $h = r$); $\lambda = \nu/s = \nu p$ in $d = 1$, $\nu d p$ in $\mathbb R^d$. So the
note's hypothesis $q+\kappa>0$ (without $q\ne0$) is right for existence, and the note does not claim
uniqueness, saying so.

Independent check: $\nabla u = p(x-x_0)$, $\Delta u = pd$, $\int m = 1$, $\int m(y)y\,dy = x_0$, so the
HJ equation reads $-\nu pd + \tfrac{p^2}2|x-x_0|^2 + \nu pd = \tfrac{q+\kappa}2|x-x_0|^2$, true as
$p^2 = q+\kappa$. $\nabla m = -(p/\nu)(x-x_0)m$, so $\nu\nabla m + m\nabla u = 0$ and
$-\nu\Delta m - \operatorname{div}(m\nabla u) = 0$. $m > 0$, both functions are $C^\infty$, $m$ and
$x\mapsto m(x)x$ are integrable. Bardi's normalisation $\min v = 0$ holds since $u(x_0) = 0$ (it is not
stated in the Lean, but $u$ is explicit, so nothing is lost).

The restriction to isotropic coefficients with $A = 0$, $R = 1$, $h = r$, $\eta = 0$ is disclosed in the
Statement (the specific equation) and the Fidelity section ("specializes to the isotropic
scalar-parameter model"), with the dictionary. Citations checked at the stated places.

## Note against Lean

Lean statement and challenge `Challenges.MFG.LinearQuadratic.StationaryIsotropic` agree verbatim; the
note's Statement matches them conjunct by conjunct. $\Delta$ is the trace of `fderiv` of `gradient`,
$\operatorname{div}$ the trace of `fderiv`, both correct for smooth functions (proved $C^\infty$ in the
statement itself); the Bochner integrals are certified by the integrability conjuncts; the volume on
`EuclideanSpace ℝ (Fin d)` is Lebesgue measure.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | source | dimension, Bardi–Priuli's $d$ |
| `hd : 0 < d` | standing | $d\ge1$; unused in the proof, harmless |
| `ν : ℝ` | source | diffusion coefficient |
| `q κ : ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas") | isotropic scalar cost coefficients, disclosed specialization via the dictionary |
| `hν : 0 < ν` | source | (45), $\nu$ positive definite |
| `hqκ : 0 < q + κ` | source | (29) first part / (45) $\hat Q > 0$ |
| `x₀ : EuclideanSpace ℝ (Fin d)` | source | reference position $h = r = x_0$ (restriction disclosed) |
| `p`, `lam`, `μ`, `u`, `m` (let-bound) | source | (30)–(32) with the dictionary |
| conclusion: smoothness, $m>0$, integrability, mass 1, first moment $x_0$, HJ, FP | source | system (28)/(44) and its normalisations |

No binder is in excess.

**Constants and witnesses.** The solution is explicit; nothing existential. **Vacuity.** Hypotheses
satisfiable ($q=\kappa=\nu=1$); the conclusion has content (the HJ equation depends on $q,\kappa$
through the mean). **Junk values.** None: `rpow` base $p/(2\pi\nu) > 0$, `Real.sqrt` of a positive
number, derivatives of smooth functions, integrals of integrable functions (certified in the
statement). **Mechanical warnings.** `mfg.py coherence` prints none for this statement.

Verdict: PASS
