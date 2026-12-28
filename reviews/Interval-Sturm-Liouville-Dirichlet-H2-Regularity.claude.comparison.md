# Fidelity comparison: Interval-Sturm-Liouville-Dirichlet-H2-Regularity

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is the $H^2$-regularity paragraph of Brezis §8.4 Example 2: if $u$ satisfies (19), then $pu' \in H^1$, $u' = (1/p)(pu') \in H^1$, and $u \in H^2$, with the equation holding a.e. in both divergence and expanded form. The Lean drops the source's $q \ge 0$ and $u \in H^1_0$, which only generalizes it. I verify the generalization below. No `excess` hypothesis.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.4, Example 2, printed p. 224 ("It is clear from (19) that $pu' \in H^1$; thus (by Corollary 8.10) $u' = (1/p)(pu') \in H^1$ and hence $u \in H^2$").

- The setting is that of Example 2: $p \in C^1(\bar I)$ with $p \ge \alpha > 0$, $q \in C(\bar I)$, $f \in L^2(I)$.
- $u \in H^1_0$ solves (19), $\int pu'v' + \int quv = \int fv$ for all $v \in H^1_0$. Here $q \ge 0$ is needed only for existence.
- The conclusions are $pu' \in H^1$ with $(pu')' = qu - f$, $u' \in H^1$ and $u \in H^2$, so that $-(pu')' + qu = f$ a.e.
- Convention: $H^1$ functions have continuous representatives on $\bar I$.

## Note against source

The note states the three conclusions:

- a continuous representative $u_1'$ of $u'$ that is a weak derivative of $u$;
- $pu_1' \in L^2$ with weak derivative $\mathrm{flux}' \in L^2$ and $-\mathrm{flux}' + qu = f$ a.e.;
- $u_1' \in H^1$ with weak derivative $u''$ and $-(p'u_1' + pu'') + qu = f$ a.e.

This is the source's claim. The note explains that $q \ge 0$ and the boundary values are dropped.

## Lean against note

The Lean is identical to the challenge, which I checked by diff.

**Generalization check (my own sketch).** Take $u, u' \in L^2$ with $u'$ the weak derivative, and suppose (19) holds for all $v \in H^1_0$. Testing with $v \in C^1_c(0,1)$ gives $\int (pu')\varphi' = \int (qu - f)\varphi$. So $pu'$ has weak derivative $qu - f$, which lies in $L^2$ because $q$ is bounded on $[0,1]$. Then $pu' \in H^1$ has a continuous representative $J$. Since $p \ge \alpha$ and $p \in C^1$, $J/p \in H^1 \cap C(\bar I)$ by the product rule (Corollary 8.10), with derivative $(qu - f)/p - Jp'/p^2$. Put $u_1' = J/p$, which is a.e. equal to $u'$. Then
$$-(p'u_1' + p u'') + qu = -(p'J/p + (qu - f) - Jp'/p) + qu = f \text{ a.e.}$$
Neither the sign of $q$ nor the boundary values of $u$ were used, so the generalized statement is true. Dropping hypotheses creates no binder rows.

**Clauses.**

- `ContinuousOn u₁' (Icc 0 1)` and `u' =ᵐ u₁'` pin $u_1'$ down on $[0,1]$.
- `flux'` and `u''` are pinned a.e. by weak-derivative uniqueness.
- `deriv p` is genuine because $p \in C^1(\mathbb{R})$.
- The expanded equation is the product-rule expansion of $(pu')'$.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `p q f u u' : ℝ → ℝ` | typing | carriers |
| `α`, `hα : 0 < α` | source | $p \ge \alpha > 0$ |
| `hp : ContDiff ℝ 1 p` | source | $p \in C^1(\bar I)$ through a global extension; only values on $[0,1]$ and `deriv p` there enter |
| `hp_coer` on `Icc 0 1` | source | $p \ge \alpha$, equivalent on $\bar I$ by continuity |
| `hq : ContinuousOn q (Icc 0 1)` | source | $q \in C(\bar I)$ |
| `hf : MemLp f 2 …` | source | $f \in L^2$ |
| `hu`, `hu'`, `hu_weak` | source | $u \in H^1$ (the source has $u \in H^1_0$, which is stronger) |
| `hu_sol` (inner `v v'` in $H^1_0$ form) | source | (19) |

The statement uses no project definitions.

## Vacuity and junk values

- `deriv φ` and `deriv p` are taken only for $C^1$ functions.
- All integrands are $L^2 \cdot L^2$ or $L^2 \cdot$ bounded continuous, so none defaults to 0.
- There is no division.
- The hypotheses are satisfiable, for example by the weak solution of the companion note, or simply by $u = u' = 0$ and $f = 0$.
- The conclusion is not degenerate, since each witness is pinned a.e.

## Constants and witnesses

No constants. The witnesses $u_1'$, $\mathrm{flux}'$ and $u''$ are determined by $u$, $p$, $q$ and $f$, as in the source.
