# Fidelity comparison: Interval-Sturm-Liouville-Dirichlet-Classical-Regularity

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is the last clause of Brezis §8.4 Example 2: for $f \in C(\bar I)$, the solution is $C^2(\bar I)$ and solves (18) classically. The Lean gives a globally $C^2$ function $u$ with $u(0) = u(1) = 0$ that solves $-(pu')' + qu = f$ at every point of $[0,1]$. It also states that $u$ satisfies the weak formulation (19), which identifies $u$ with the Lax–Milgram solution, and that $u$ is unique among $C^2$ classical solutions. Using global $C^2$ is equivalent to $C^2(\bar I)$. No `excess` hypothesis.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.4, Example 2, printed p. 224 ("Finally, if $f \in C(\bar I)$, then $pu' \in C^1(\bar I)$, … i.e., $u \in C^2(\bar I)$. … we conclude that $u$ is a classical solution of (18)").

- The setting is that of Example 2: $p \in C^1(\bar I)$ with $p \ge \alpha > 0$, $q \in C(\bar I)$ with $q \ge 0$ (used for existence), and here $f \in C(\bar I)$.
- The conclusion is that the unique weak solution $u \in H^1_0$ of (19) lies in $C^2(\bar I)$ and solves $-(pu')' + qu = f$ on $\bar I$ with $u(0) = u(1) = 0$.
- Quantifiers: for all $p, q, f$ there exists $u$, determined uniquely. No constants are involved.

## Note against source

The note claims existence of a $C^2$ classical solution, the weak identity against $H^1_0$, and uniqueness among $C^2$ classical solutions. Together, the weak identity and the uniqueness of the weak solution (companion note) show that this $u$ is Brezis's $u$. So the note expresses "the weak solution is $C^2$ and classical", and nothing is lost.

## Lean against note

The Lean is identical to the challenge, which I checked by diff.

- **`ContDiff ℝ 2 u` (global).** Every $C^2(\bar I)$ function extends to a $C^2(\mathbb{R})$ function, for example by a quadratic Taylor continuation at each endpoint. So existence of a global $C^2$ solution is equivalent to existence of a $C^2(\bar I)$ one.
- **The pointwise equation on `Icc 0 1`.** Since $p \in C^1(\mathbb{R})$ and $u \in C^2(\mathbb{R})$, the map `fun y => p y * deriv u y` is $C^1$ on $\mathbb{R}$. So `deriv` of it is genuine everywhere, and at $0$ and $1$ it equals the one-sided derivative within $[0,1]$. The equation therefore depends only on $u$ restricted to $[0,1]$.
- **Uniqueness class.** It is global-$C^2$ functions $w$ with $w(0) = w(1) = 0$ and the equation on $[0,1]$. Any $C^2(\bar I)$ classical solution extends to such a $w$ with the same values on $[0,1]$, so the class is equivalent to the source's.
- **Weak identity.** It holds against all $H^1_0$ pairs written inline, as in the companion note.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `p q f : ℝ → ℝ` | typing | carriers |
| `α`, `hα : 0 < α` | source | $p \ge \alpha > 0$ |
| `hp : ContDiff ℝ 1 p` | source | $p \in C^1(\bar I)$ through a global extension |
| `hp_coer` on `Icc 0 1` | source | $p \ge \alpha$ |
| `hq : ContinuousOn q (Icc 0 1)` | source | $q \in C(\bar I)$ |
| `hq_nonneg` on `Icc 0 1` | source | $q \ge 0$ (Example 2, for existence) |
| `hf : ContinuousOn f (Icc 0 1)` | source | $f \in C(\bar I)$ |
| inner `v v'` (the $H^1_0$ test pair) | source | test functions of (19) |
| uniqueness `w`, `ContDiff ℝ 2 w`, `w 0 = 0`, `w 1 = 0`, pointwise equation | source | $w$ a classical solution of (18) |

The statement uses no project definitions.

## Vacuity and junk values

- Every `deriv` is applied to a globally $C^1$ function: $u$, $w$, $p \cdot u'$ and $p \cdot w'$.
- The integrals in the weak identity are of $L^2$ functions times bounded continuous ones, so they are genuine.
- There is no division.
- The hypotheses are satisfiable, for example with $p = 1$, $q = 0$, $f = 0$ and $u = 0$.

## Constants and witnesses

The witness $u$ depends on $p$, $q$ and $f$, and no constants appear, which matches the source.
