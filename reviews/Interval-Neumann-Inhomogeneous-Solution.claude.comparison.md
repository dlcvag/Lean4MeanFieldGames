# Fidelity comparison: Interval-Neumann-Inhomogeneous-Solution

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean states Brezis Proposition 8.18 in full except its last sentence ($C^2$ regularity, which is a separate note). It covers existence of $u \in H^2(0,1)$ solving $-u'' + u = f$, $u'(0) = \alpha$, $u'(1) = \beta$; the weak formulation, with the source's boundary terms and signs; minimality of the source's energy over $H^1(0,1)$; and uniqueness among $H^2$ solutions. $H^1$ and $H^2$ are written inline through continuous representatives and weak-derivative identities, and every integral is genuine. No `excess` hypothesis.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.4, Example 4, equation (24) and Proposition 8.18, printed p. 226.

- $I = (0,1)$, and $\alpha, \beta \in \mathbb{R}$ are arbitrary. $f \in L^2(I)$ is arbitrary.
- The problem is $-u'' + u = f$ on $I$, with $u'(0) = \alpha$ and $u'(1) = \beta$.
- The conclusion is that there exists a unique $u \in H^2(I)$ satisfying (24), and $u$ minimizes $\tfrac12\int (v'^2 + v^2) - \int f v + \alpha v(0) - \beta v(1)$ over $v \in H^1(I)$.
- In the proof, $u$ satisfies $\int u'v' + \int uv = \int fv - \alpha v(0) + \beta v(1)$ for every $v \in H^1(I)$.
- Standing conventions: $H^1$ functions are identified with their continuous representatives on $\bar I$ (Theorem 8.2). For $u \in H^2$, $u' \in C(\bar I)$, so the boundary values make sense (footnote 13, p. 225).
- Quantifiers: for all $\alpha, \beta$ and $f$, there exists a unique $u$. No constants are involved.

## Note against source

The note states existence of $(u, u', u'')$ in $H^2$ form, the a.e. equation, the boundary values on the continuous $u'$, the weak identity and minimality over all continuous-representative $H^1$ pairs, and uniqueness among $H^2$ triples with the same boundary values. This is Proposition 8.18 without its final $C^2$ sentence, and the note says so. Nothing is restricted. Including the weak identity is a harmless strengthening, since it is the source's own (proof) formulation.

## Lean against note

The Lean declaration `PDEBase.Elliptic.interval_neumann_inhomogeneous_solution` is textually identical (whitespace aside) to the challenge in `Challenges/PDEBase/Elliptic/IntervalSturmLiouville.lean`, which I checked by diff. The file's extra `open AnalysisBase.Sobolev` shadows none of `deriv`, `MemLp`, `HasCompactSupport` or `tsupport`.

- **$H^1$ membership.** It is written as `ContinuousOn u (Icc 0 1)`, `MemLp u 2`, `MemLp u' 2` on `volume.restrict (Ioo 0 1)`, and $\int_0^1 u\varphi' = -\int_0^1 u'\varphi$ for every $\varphi \in C^1$ with `HasCompactSupport φ` and `tsupport φ ⊆ Ioo 0 1`. This is exactly $C^1_c(0,1)$, which is equivalent to testing with $C^\infty_c$, and it avoids the `HasCompactSupport`-on-restricted-measure trap.
- **Boundary values.** `u' 0 = α` and `u' 1 = β` are taken on `u'` with `ContinuousOn u' (Icc 0 1)`. A continuous-on-$[0,1]$ function that is a.e. equal to the weak derivative is unique on $[0,1]$, so these are the source's $u'(0)$ and $u'(1)$. The same holds for `u 0` and `u 1` in the energy.
- **Test class.** It is `v` continuous on $[0,1]$ with $v, v' \in L^2$ and the weak identity. Every element of $H^1(0,1)$ has such a representative, and every such pair lies in $H^1$, so the class is exactly $H^1(0,1)$.
- **Signs.** The weak identity is $\int u'v' + \int uv = \int fv - \alpha v(0) + \beta v(1)$, and the energy carries $+\alpha v(0) - \beta v(1)$. Both match Brezis.
- **Uniqueness class.** It is $v, v'$ continuous on $[0,1]$, $v'' \in L^2$, two weak-derivative identities, the a.e. equation and the boundary values. This is exactly the set of $H^2$ solutions of (24), and the conclusion is equality on $[0,1]$ and a.e. equality of $v''$.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `α β : ℝ` | source | Neumann data $\alpha, \beta \in \mathbb{R}$ |
| `f : ℝ → ℝ` | typing | carrier of $f$; only its class on $(0,1)$ matters |
| `hf : MemLp f 2 (volume.restrict (Ioo 0 1))` | source | $f \in L^2(I)$ |
| inner test binders `v v'`, `ContinuousOn v (Icc 0 1)`, `MemLp v 2`, `MemLp v' 2`, weak identity | source | $v \in H^1(I)$ via its continuous representative |
| uniqueness binders `v v' v''`, continuity of `v` and `v'`, `v' 0 = α`, `v' 1 = β`, three `MemLp`, two weak identities, a.e. equation | source | $v \in H^2(I)$ solves (24) |

The statement uses no project-defined structure or definition.

## Vacuity and junk values

- `deriv φ` is applied only to `ContDiff ℝ 1 φ`, so it is genuine.
- Every integrand is a product of two $L^2(0,1)$ functions or of an $L^2$ function and a bounded continuous one, so it is integrable and no interval integral defaults to 0.
- There is no division, no `essSup` and no `Classical.choose`.
- The hypotheses are satisfiable: any $f \in L^2$ works. For example $\alpha = \beta = 0$ and $f = 0$ give $u = 0$.
- The existential witnesses are pinned down a.e. by weak-derivative uniqueness, so the conclusion cannot be met degenerately.

## Constants and witnesses

The witness $(u, u', u'')$ depends on $\alpha$, $\beta$ and $f$ only. No constants appear, which matches the source.
