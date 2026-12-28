# Audit comparison: `GPSM16-Lemma-Parameters`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

- **Source:** Gomes, Pimentel, and Sánchez-Morgado, *Time-Dependent Mean-Field Games in the Superquadratic Case* (2016), `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`, Lemma `techlemma` (Lemma 7.2, lines 1304–1322), with definitions `eq:eq3sec84` and `eq:eq4sec84` from Theorem `cor:cor2sec84` (lines 442–450) and standing Assumption A4 (`\label{ag2}`, line 337: $g(m) = m^\alpha$ for some $\alpha > 0$).
- **Premises in source:**
  - $d > 2$ (in the paper's PDE setting $d \in \mathbb{N}$ is the dimension of $\mathbb{T}^d$, though Lemma `techlemma` states only $d > 2$ and its algebraic proof uses only real arithmetic with $d > 2$).
  - $0 \le \mu < 1$ (explicit in Lemma `techlemma`, line 1306).
  - $\alpha > 0$ (standing Assumption A4, line 337; omitted from Lemma `techlemma`'s text and recorded in `paper_registry/misprints/GomesPimentelSanchezMorgado2016.md`).
  - $\alpha < \frac{2}{d(1+\mu)-2}$ (explicit in equation `alfacond`, line 1309).
- **Conclusion in source:** There exist $\beta_0 \in [1, \frac{d(1+\mu)}{d(1+\mu)-2})$, $\theta > 1$, $\tilde\theta > 1$, $0 \le \upsilon \le 1$, $0 \le \tilde\upsilon \le 1$ such that for $r = \frac{d(\theta-1)+2}{2}$, $\tilde r = \frac{d(\tilde\theta-1)+2}{2}$, $p = \frac{\theta\beta_0}{(\theta+\upsilon-\theta\upsilon)\alpha}$, and $\tilde p = \frac{\tilde\theta\beta_0}{(\tilde\theta+\tilde\upsilon-\tilde\theta\tilde\upsilon)\alpha}$, we have $p > d$, $\tilde p > \frac{d}{2}$, and $\frac{2(1+\mu)\alpha}{(1-\mu)\beta_0}(\frac{r\upsilon}{\theta} + \frac{\tilde r\tilde\upsilon}{\tilde\theta}) < 1$.

## Binder table

Target declaration: `SuperquadraticMFGParameters.Theorems.exists_parameters` in `Challenges.Papers.GomesPimentelSanchezMorgado2016.ParameterLemma`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℝ}` | ruled | Generalizes the integer dimension $d \in \mathbb{N}$ of $\mathbb{T}^d$ to a real number `d : ℝ` with `2 < d`, as permitted by plan.md section 14; see proof sketch below. |
| `{μ : ℝ}` | source | Explicit parameter $\mu$ in Lemma `techlemma`, line 1306. |
| `{α : ℝ}` | source | Explicit parameter $\alpha$ in Lemma `techlemma`, line 1309. |
| `(hd : 2 < d)` | source | Explicit hypothesis $d > 2$ in Lemma `techlemma`, line 1306. |
| `(hμ₀ : 0 ≤ μ)` | source | Explicit hypothesis $0 \le \mu$ in Lemma `techlemma`, line 1306. |
| `(hμ₁ : μ < 1)` | source | Explicit hypothesis $\mu < 1$ in Lemma `techlemma`, line 1306. |
| `(hα₀ : 0 < α)` | standing | Standing Assumption A4 (`\label{ag2}`, line 337: $\alpha > 0$), omitted in Lemma `techlemma` and recorded in `paper_registry/misprints/GomesPimentelSanchezMorgado2016.md`; required to avoid division by zero or negative $p$. |
| `(hα : α < 2 / (d * (1 + μ) - 2))` | source | Explicit upper bound `\eqref{alfacond}` in Lemma `techlemma`, line 1309. |

## Generalization proof sketch

For any natural number $n \in \mathbb{N}$ with $n > 2$, casting $d := (n : \mathbb{R})$ satisfies $2 < d$ by `Nat.ofNat_lt_cast`. Applying `exists_parameters` to $d = (n : \mathbb{R})$ yields the exact real witnesses $\beta_0, \theta, \theta', \upsilon, \upsilon'$ satisfying all inequalities of Lemma `techlemma` for dimension $n$.

## Statement, definitions, and vacuity check

- **Note vs. Lean:** The note `GPSM16-Lemma-Parameters.md` matches `SuperquadraticMFGParameters.Theorems.exists_parameters` clause by clause, with `θ', υ'` corresponding to $\tilde\theta, \tilde\upsilon$ and the definitions of $r, \tilde r, p, \tilde p$ expanded identically.
- **No junk values or vacuity:** Every denominator is strictly positive under the hypotheses and existential constraints:
  - $d(1+\mu) - 2 > 2 \cdot 1 - 2 = 0$;
  - $\theta + \upsilon - \theta\upsilon = \theta(1-\upsilon) + \upsilon > 0$ (since $\theta > 1$ and $0 \le \upsilon \le 1$) and similarly for $\theta', \upsilon'$;
  - $\alpha > 0$, $1 - \mu > 0$, $\beta_0 \ge 1 > 0$, $\theta > 1 > 0$, $\theta' > 1 > 0$.
- **Auxiliary condition $p > 1$, $\tilde p > 1$:** In equation `eq:eq4sec84`, $p_{\upsilon,\theta} > 1$ is also required for Theorem `cor:cor2sec84`; since $d > 2$, $p > d > 2 > 1$ and $\tilde p > d/2 > 1$ hold automatically.
- **Fidelity section:** Accurately documents the explicit $\alpha > 0$ hypothesis, the real-valued $d$, the automatic $p > 1$, and the harmless proof typos.

## Coherence warnings

`mfg.py coherence` reports `warning: GPSM16-Lemma-Parameters is proved, but task GPSM16-PARAMETER-LEMMA is open` (a task-tracking bookkeeping warning, not a mathematical or formalization fidelity issue).
