# Fidelity comparison: Heat-Uniqueness-Bounded-Domain

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Evans §2.3.3 Theorem 5. It states uniqueness of $u \in C^2_1(U_T)\cap C(\overline{U_T})$ solving $u_t - \Delta u = f$ in $U_T = U\times(0,T]$ (top face included, via `derivWithin` on $(0,T]$) with $u = g$ on $\Gamma_T$. Lean's `closure U ×ˢ {0} ∪ frontier U ×ˢ Icc 0 T` equals Evans's $\Gamma_T = \overline{U_T} - U_T$ for open $U$. No `excess` hypothesis. One hypothesis, `hUne : U.Nonempty`, is not printed. I classify it as standing, as earlier audits did, and it loses nothing: for $U = \emptyset$ the conclusion is vacuous. It could simply be dropped.

## Source premises (read before the Lean)

L. C. Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §2.3.2 (definitions) and §2.3.3, Theorem 5, printed pp. 52, 57; Appendix A for $C^2_1$.

- Standing (§2.3.2): $U \subset \mathbb{R}^n$ is open and bounded, $T > 0$ is fixed; $U_T := U\times(0,T]$; $\Gamma_T := \overline{U_T} - U_T$. Evans stresses that $U_T$ includes the top $U\times\{t = T\}$.
- $C^2_1(U_T)$: $u, D_xu, D^2_xu, u_t \in C(U_T)$.
- Theorem 5: $g \in C(\Gamma_T)$, $f \in C(U_T)$. At most one $u \in C^2_1(U_T)\cap C(\overline{U_T})$ solves (22) $u_t - \Delta u = f$ in $U_T$, $u = g$ on $\Gamma_T$.

## Note against source

Faithful. It discloses $n \ge 1$ and $U \ne \emptyset$ as explicit, and the total-function encoding of $f, g, u_k$.

## Lean against note

The Lean equals the challenge (`heat_uniqueness_bounded` in `Challenges.PDEBase.Parabolic.HeatUniqueness`; normalized texts identical).

- **$\Gamma_T$.** $\overline{U_T} = \overline U\times[0,T]$, and removing $U\times(0,T]$ leaves $\overline U\times\{0\}\cup(\overline U\setminus U)\times[0,T]$. Since $U$ is open, $\overline U\setminus U = \partial U$ (`frontier U`). So the Lean set is $\Gamma_T$.
- **$\overline{U_T}$.** `closure (U ×ˢ Ioc 0 T)`, used for continuity and the conclusion, as in the source.
- **Regularity.** `ContDiffOn ℝ 2` on open $U$ makes `fderiv` genuine; the time slices are $C^1$ on $(0,T]$, and `derivWithin … (Ioc 0 T)` is the genuine one-sided derivative at $t = T$ (the set has unique derivatives because $T > 0$). Together with the joint continuity hypotheses this is exactly $C^2_1(U_T)$.
- **PDE** on $U\times(0,T]$, including the top, as in Evans.

**Check.** Apply the weak maximum principle (Theorem 4(i)) to $\pm(u_1 - u_2)$, which solves the homogeneous equation and vanishes on $\Gamma_T$.

Satisfiable: zero data on any nonempty bounded open $U$.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n`, `hn : 0 < n` | standing | $\mathbb{R}^n$, $n \ge 1$ |
| `U`, `hU : IsOpen U`, `hUb : Bornology.IsBounded U` | standing | §2.3.2: "$U \subset \mathbb{R}^n$ is open and bounded" |
| `hUne : U.Nonempty` | standing | an open region where the equation is posed is taken nonempty; the case $U = \emptyset$ is vacuous (the conclusion ranges over the empty set), so nothing is lost |
| `T`, `hT : 0 < T` | standing | §2.3.2: "fix a time $T > 0$" |
| `f`, `g`, `u₁`, `u₂` | typing | carriers, total on $\mathbb{R}^n\times\mathbb{R}$ |
| `hf_cont` | source | $f \in C(U_T)$ |
| `hg_cont` | source | $g \in C(\Gamma_T)$ |
| `hu₁x`, `hu₁t`, `hu₁x_cont`, `hu₁xx_cont`, `hu₁t_cont` | source | $u_1 \in C^2_1(U_T)$ |
| `hu₁c` | source | $u_1 \in C(\overline{U_T})$ |
| `hu₂x`, `hu₂t`, `hu₂x_cont`, `hu₂xx_cont`, `hu₂t_cont` | source | $u_2 \in C^2_1(U_T)$ |
| `hu₂c` | source | $u_2 \in C(\overline{U_T})$ |
| `hpde₁`, `hpde₂` | source | (22), $u_t - \Delta u = f$ in $U_T$ |
| `hbd₁`, `hbd₂` | source | (22), $u = g$ on $\Gamma_T$ |

## Constants and witnesses

None.

## Readability

Long but standard.
