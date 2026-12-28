# Claude audit: Torus-Sobolev-Smooth-Multiplier

Auditor: claude (anthropic), 15 December 2026. Fingerprint 018c8f671283f2138f6f63933bc1e69a0fad7b72cf202716627b25eac5320eaf.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the source first, as if
the statement were new.

## Premises first (from the source)

Evans, *Partial Differential Equations*, second edition (2010), §5.2.3, Theorem 1, printed p. 261.
Standing (§5.2): $U \subset \mathbb R^n$ open, $1 \le p \le \infty$, $k$ a nonnegative integer, weak
derivatives tested against $C_c^\infty(U)$. Theorem 1 assumes $u, v \in W^{k,p}(U)$, $|\alpha| \le k$;
(iv): if $\zeta \in C_c^\infty(U)$ then $\zeta u \in W^{k,p}(U)$ and
$D^\alpha(\zeta u) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} D^\beta \zeta\, D^{\alpha-\beta} u$
(Leibniz). For $k = 1$, $|\alpha| = 1$: $\partial_i(\zeta u) = \zeta\, \partial_i u + u\, \partial_i \zeta$.
Quantifiers: every $u$, every $\zeta$; no constants.

## Source against note

The note is the case $k = 1$ (it says "Only $k=1$ is stated here"; the Statement names
$W^{1,p}$, the only torus Sobolev space defined), on the normalized torus, with $\zeta$ a smooth
$\mathbb Z^d$-periodic function, for $1 \le p \le \infty$, the source's range. On the compact torus every
smooth function plays the role of $C_c^\infty(U)$; its lift is periodic, not compactly supported, and the
Fidelity section says so. Restriction to $k = 1$: stated plainly in the title-and-Statement ($W^{1,p}$)
and in Fidelity, true as written; ruled under the stepping-stone paragraph of plan.md section 7.

**Proof sketch on the torus (my own).** $\varphi$ and $\partial_i\varphi$ are bounded (continuous,
periodic), so $\varphi u$, $\varphi \partial_i u + u \partial_i \varphi \in L^p$. For a smooth periodic test
$\psi$, $\varphi\psi$ is a smooth periodic test, and
$\int \varphi u\, \partial_i\psi = \int u\, \partial_i(\varphi\psi) - \int u \psi\, \partial_i\varphi
= -\int (\varphi\, \partial_i u + u\, \partial_i\varphi)\psi$. True for every $p \in [1,\infty]$.

## Note against Lean

Lean `AnalysisBase.Sobolev.torus_sobolev_smooth_multiplier`, challenge
`Challenges.AnalysisBase.Sobolev.TorusProducts`: the same signature as the note's generated block.
`SmoothPeriodic d` (`lean/AnalysisBase/Spec/Domains/Torus.lean`) bundles `toFun`, `smooth : ContDiff ℝ ∞`
and `periodic` (integer translates); `toTorus` evaluates it on the half-open cell section and
`derivToTorus i` evaluates the classical `fderiv` in direction $e_i$ there. `Torus.W1p` is the closed
weak-gradient graph tested against these functions.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | source | the dimension $n$; $d = 0$ leaves only the value identity |
| `p : ℝ≥0∞` | source | the exponent |
| `[Fact (1 ≤ p)]` | source | $1 \le p \le \infty$ (Evans's standing range) |
| `u : Torus.W1p d p` | ruled (plan.md section 7, restricted statements, 22 November 2026; plan.md section 14, Sobolev spaces on the torus) | $u \in W^{k,p}(U)$, here $k = 1$ on the torus; sketch above |
| `Torus.W1p` membership: value and gradient classes in $L^p$ | source | definition of $W^{1,p}$ |
| `Torus.W1p` membership: weak identity against every `SmoothPeriodic d` test | ruled (plan.md section 14, Sobolev spaces on the torus) | periodic smooth tests replace $C_c^\infty(U)$ tests |
| `φ : SmoothPeriodic d` | ruled (plan.md section 14, Sobolev spaces on the torus) | $\zeta \in C_c^\infty(U)$ becomes a smooth function on the compact torus |
| field `SmoothPeriodic.toFun` | source | $\zeta$ |
| field `SmoothPeriodic.smooth` | source | $\zeta \in C^\infty$ |
| field `SmoothPeriodic.periodic` | ruled (plan.md section 14, Sobolev spaces on the torus) | descends $\zeta$ to the torus, replacing compact support |
| conclusion `∃ w : Torus.W1p d p` | source | $\zeta u \in W^{1,p}$ |
| conclusion `value w =ᵐ φ.toTorus * value u` | source | $w = \zeta u$ |
| conclusion `∀ i, gradient i w =ᵐ φ.toTorus * gradient i u + value u * φ.derivToTorus i` | source | Leibniz rule, $|\alpha| = 1$ |

**Constants and witnesses.** None; $w$ is unique by `Torus.value_injective`.

## Vacuity, junk values, definitions

- Vacuity: satisfiable (`u = 0`, $\varphi$ constant, `Torus.constantTest`).
- Junk values: `derivToTorus` uses `fderiv`, but `smooth` makes $\varphi$ differentiable everywhere, so
  it is the true derivative. No integral or division in the statement.
- Definitions: `toTorus` uses the measurable cell section; by periodicity it is the descended function.
- Readability: standard.
- Weak target: the first-order case only, which the note says; not presented as the source's general
  Leibniz formula.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
