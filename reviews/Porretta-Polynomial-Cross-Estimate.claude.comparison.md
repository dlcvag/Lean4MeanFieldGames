# Claude audit: Porretta-Polynomial-Cross-Estimate

Auditor: claude (anthropic), worker claude-audit-a, 5 December 2026. Fingerprint
8995534c5167116c7a1f7692b4740ebde33e4129c1727b3400c3279bb793379c.

## Premises first (written from the source before reading the Lean or the challenge)

Source checked: Gomes, Pimentel and Voskanyan (2016), `literature/books/GomesPimentelVoskanyan2016.pdf`,
§6.8, Lemma 6.15 and Corollary 6.16, printed p. 68, proof pp. 68–69.

- Standing setting of Chapter 6 (p. 61): the time-dependent MFG (6.2)–(6.3) on $\mathbb T^d\times[0,T]$,
  $-u_t - \epsilon\Delta u + |Du|^2/2 + V = F(m)$, $m_t - \epsilon\Delta m - \operatorname{div}(mDu) = 0$,
  $u(x,T) = u_T(x)$, $m(x,0) = m_0(x)$, $m \ge 0$, $m_0 > 0$, $\int m_0 = 1$, $T > 0$; all functions
  $C^\infty$; $F$ is defined on $\mathbb R^+$ (or $\mathbb R^+_0$).
- Corollary 6.16: $\epsilon = 1$, $V = 0$; $m_0$ of class $C^1$ with $m_0 \ge \kappa_0 > 0$; $u_T$ of
  class $C^2$ with $u_T \ge 1$; $F$ non-decreasing and non-negative. Then for any solution and every
  $r \ge 1$: $\iint mF(m)u^{r-1} + \iint u^{r-1}|Du|^2(m+m_0) \le C\iint u^{r-1} + c_r$, "where the
  constants $c_r$, $C$ depend only on $r$, $F$, $\|m_0\|_{C^1}$ and $\|u_T\|_{C^2}$".
- Quantifiers: data bounds fixed first, then the constants, then every solution. The notation ($C$
  without subscript) and the proof suggest $C$ independent of $r$: in the proof, the terms producing
  $\iint u^{r-1}$ have coefficients $C(F,\|m_0\|_\infty)$ and $C(\delta,\|m_0\|_{C^1})$ (with $1/\kappa_0$
  entering when $\iint u^{r-1}|Du|^2$ is absorbed into the $m_0$-weighted term), while the
  $r$-dependent pieces ($c_\delta(r)\iint(m+m_0)|Du|^2$, bounded via the case $r = 1$, and the
  $u_T^r$ terms, which involve $T$ through $\iint m\,\Delta(u_T^r) \le T\sup|\Delta u_T^r|$) go into
  $c_r$. So the faithful reading is $\exists C\ \forall r\ \exists c_r$, with constants also depending
  on $\kappa_0$, $T$, $d$, which the printed list omits.

## Source against note

The note states the corollary with: torus in the periodic Euclidean-cell model; $\|m_0\|_{C^1} \le M_1$ and
$\|u_T\|_{C^2} \le M_2$ as coordinatewise pointwise bounds (equivalent up to dimensional constants,
and $C, c_r$ are chosen after $M_1, M_2$, matching the source's dependence); $C$ independent of $r$
(the reading the proof supports, as checked above); dependence on $d, T, \kappa_0$ allowed and disclosed.
One disclosed restriction: $F : \mathbb R \to \mathbb R$ monotone on all of $\mathbb R$, non-negative on
$[0,\infty)$. The Statement says so plainly, and the Fidelity section says the source asks
monotonicity only on non-negative densities, gives the counterexample $F(z) = z^2$, says this note
proves less and does not count as the source's result. This meets the three conditions of the
stepping-stone ruling. (Mathematically the gap is small: every non-decreasing $F$ on $[0,\infty)$
extends monotonically by $F(0)$ on $(-\infty,0)$, and the system only evaluates $F$ at $m \ge 0$.)

Global smoothness of $u, m$ on $\mathbb R\times\mathbb R^d$ instead of on $[0,T]\times\mathbb T^d$ loses
nothing: a function smooth up to the boundary on $[0,T]\times\mathbb T^d$ extends smoothly in $t$
(Seeley extension acts in $t$ only, so periodicity in $x$ is kept). The citation (Corollary 6.16,
printed p. 68, proof pp. 68–69) is correct.

## Note against Lean

Lean statement and challenge `Challenges.MFG.Weak.CrossEstimates` agree (checked token by token after
normalizing whitespace); the note's Statement matches them. `partialDeriv i f x = fderiv ℝ f x (eᵢ)`,
genuine for smooth $f$; `deriv (fun s => u s x) t` is the two-sided derivative of a function smooth on
$\mathbb R$; the conclusion's integrals are over $(0,T]\times(0,1]^d$ of continuous functions on a
bounded set with compact closure, so they are genuine Bochner integrals; $u \ge 1$ on $[0,T]$ by the
minimum principle, so `rpow` is used on bases $\ge 1$.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | standing | dimension of $\mathbb T^d$ |
| `T : ℝ`, `hT : 0 < T` | standing | time horizon of (6.2) |
| `κ₀ : ℝ`, `hκ₀ : 0 < κ₀` | source | $m_0 \ge \kappa_0 > 0$ |
| `M₁ M₂ : ℝ` | source | bounds standing for $\|m_0\|_{C^1}$, $\|u_T\|_{C^2}$ |
| `F : ℝ → ℝ` | typing | totalized coupling; only values on $[0,\infty)$ enter |
| `hF_mono : Monotone F` | ruled (plan.md section 7, "Restricted statements and project lemmas") | disclosed stepping stone: monotone on $\mathbb R$ instead of on $[0,\infty)$ |
| `hF_nonneg : ∀ z ≥ 0, 0 ≤ F z` | source | $F$ non-negative |
| `C > 0` before `r` | source | $C$ independent of $r$, as the proof gives |
| `r : ℝ`, `1 ≤ r` | source | $r \ge 1$ |
| `c_r > 0` | source | $c_r$ |
| `u m : ℝ → ℝᵈ → ℝ`, `m₀ u_T` | source | the solution and data |
| `ContDiff ℝ ∞ (uncurry u)`, same for `m` | standing | classical $C^\infty$ solutions (extension to $\mathbb R$ in $t$ loses nothing) |
| periodicity of `u t`, `m t` on $[0,T]$ | standing | functions on $\mathbb T^d$ |
| `0 ≤ m t x` on $[0,T]$ | standing | $m \ge 0$ |
| `m 0 = m₀`, `u T = u_T` | source | (6.3) |
| `∫ m₀ = 1` | standing | (6.3), probability density |
| `κ₀ ≤ m₀ x` | source | $m_0 \ge \kappa_0$ |
| bounds on `m₀`, `∂ᵢ m₀` by `M₁` | source | $m_0 \in C^1$ with norm $\le M_1$ |
| `1 ≤ u_T x` | source | $u_T \ge 1$ |
| bounds on `u_T`, `∂ᵢ u_T`, `∂ᵢ∂ⱼ u_T` by `M₂` | source | $u_T \in C^2$ with norm $\le M_2$ |
| HJ equation on $[0,T]$ | source | (6.2) with $\epsilon = 1$, $V = 0$ |
| FP equation on $[0,T]$ | source | (6.2) with $\epsilon = 1$ |
| conclusion inequality | source | Corollary 6.16's estimate |

No binder is in excess.

**Constants.** $C$ depends on $d, T, \kappa_0, M_1, M_2, F$ and not on $r$; $c_r$ additionally on $r$.
This matches the proof; the extra dependence on $d, T, \kappa_0$ beyond the printed list is genuine and
disclosed. **Vacuity.** For $0 < \kappa_0 \le 1 \le M_1, M_2$ the constant solution $m \equiv 1$,
$u = 1 + F(1)(T-t)$ satisfies all hypotheses (as the note says); other parameter values make the
inner hypotheses unsatisfiable, as usual for an a priori estimate with arbitrary bound parameters.
**Junk values.** None, as argued above (no division by variables, `rpow` on bases $\ge 1$, integrals of
bounded continuous functions on bounded sets, derivatives of smooth functions). **Mechanical
warnings.** `mfg.py coherence` prints none for this statement.

Verdict: PASS
