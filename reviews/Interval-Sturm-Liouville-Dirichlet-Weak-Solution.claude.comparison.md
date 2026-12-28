# Fidelity comparison: Interval-Sturm-Liouville-Dirichlet-Weak-Solution

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Brezis §8.4 Example 2, (18) and (19), together with the minimization statement. Under $p \in C^1$ with $p \ge \alpha > 0$, $q \in C$ with $q \ge 0$, and $f \in L^2$, it gives existence of $u \in H^1_0(0,1)$ with $a(u,v) = \int fv$ for all $v \in H^1_0$, minimality of $\tfrac12 a(v,v) - \int fv$, and uniqueness. $H^1_0$ is written inline through a continuous representative vanishing at $0$ and $1$. No `excess` hypothesis.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.4, Example 2, printed pp. 223–224.

- $I = (0,1)$, $p \in C^1(\bar I)$, $q \in C(\bar I)$ and $f \in L^2(I)$, with $p(x) \ge \alpha > 0$ for all $x \in I$.
- For coercivity, $q \ge 0$ on $I$.
- Lax–Milgram gives a unique $u \in H^1_0$ with $a(u,v) = \int pu'v' + \int quv = \int fv$ for all $v \in H^1_0$ (19). Moreover $u$ minimizes $\tfrac12 \int (pv'^2 + qv^2) - \int fv$ over $H^1_0$.
- Convention: $H^1_0$ functions are continuous on $\bar I$ and vanish at $0$ and $1$ (Theorem 8.12).
- Quantifiers: for all $p, q, f, \alpha$ as above there exists a unique $u$. No constants are claimed.
- Since $p$ and $q$ are continuous, $p \ge \alpha$ and $q \ge 0$ on $I$ are equivalent to the same bounds on $\bar I$.

## Note against source

The note states existence of an admissible $(u,u')$, the variational identity and energy minimality for every admissible $(v,v')$, and uniqueness among admissible pairs satisfying the identity. This is the source's claim. Only the symmetric case $r = 0$ of (20) is formalized, and the note says so. That part is a separate assertion in the source, not lost content of (18) and (19).

## Lean against note

The Lean is identical to the challenge in `Challenges/PDEBase/Elliptic/IntervalSturmLiouville.lean`, which I checked by diff.

- **`hp : ContDiff ℝ 1 p`.** This is global. The statement uses $p$ only on $[0,1]$, in integrals and in `hp_coer`, and every $p \in C^1(\bar I)$ has a $C^1(\mathbb{R})$ extension, for instance by affine continuation with the one-sided derivatives. So nothing is lost relative to $p \in C^1(\bar I)$.
- **`hp_coer` and `hq_nonneg`.** These are on `Icc 0 1`, which is equivalent to the source's bounds on $I$ by continuity.
- **Admissible pairs.** These are `ContinuousOn v (Icc 0 1)`, `v 0 = 0`, `v 1 = 0`, $v, v' \in L^2$, and the weak identity against $C^1_c(0,1)$ (`tsupport φ ⊆ Ioo 0 1`). This is exactly $H^1_0(0,1)$ by Theorem 8.12.
- **Uniqueness.** It is pointwise on $[0,1]$ for the continuous representative, and a.e. for $v'$.
- **Energy.** It is `(1/2) * ∫ (p u'^2 + q u^2) - ∫ f u`, which is the source's.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `p q f : ℝ → ℝ` | typing | carriers |
| `α : ℝ`, `hα : 0 < α` | source | $\alpha > 0$ |
| `hp : ContDiff ℝ 1 p` | source | $p \in C^1(\bar I)$, through a global extension; only values on $[0,1]$ enter |
| `hp_coer : ∀ x ∈ Icc 0 1, α ≤ p x` | source | $p \ge \alpha$ on $I$, equivalent on $\bar I$ by continuity |
| `hq : ContinuousOn q (Icc 0 1)` | source | $q \in C(\bar I)$ |
| `hq_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ q x` | source | $q \ge 0$ (coercivity) |
| `hf : MemLp f 2 …` | source | $f \in L^2(I)$ |
| inner `v v'` and `w w'` with continuity, zero boundary values, `MemLp`, weak identity | source | $v, w \in H^1_0(I)$ |
| uniqueness premise (identity of `v` against all admissible `w`) | source | $v$ solves (19) |

The statement uses no project definitions.

## Vacuity and junk values

- `deriv φ` is applied only to $C^1$ functions $\varphi$.
- $p$ and $q$ are bounded on $[0,1]$ and $u, u', v, v', f \in L^2$, so every integrand is integrable.
- There is no division and no choice.
- The hypotheses are satisfiable, for example with $p = 1$, $\alpha = 1$, $q = 0$, $f = 0$.
- The witnesses are pinned down, since the weak derivative is unique a.e. and the continuous representative is unique on $[0,1]$.

## Constants and witnesses

The witness depends on $p$, $q$ and $f$, and no constants appear, which matches the source.
