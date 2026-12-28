# Claude audit: Torus-Lipschitz-Chain-Rule

Auditor: claude (anthropic), 15 December 2026. Fingerprint 50b064f0793cc21b2104027c64a1429a06476fa91c791aa4f28dc3d632668542.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the source first, as if
the statement were new.

## Premises first (from the source)

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §4.2.2,
printed p. 153. Standing: $U \subset \mathbb R^n$ open; "Assume $1 \le p < \infty$" for the whole of
Theorem 4.4. Theorem 4.4(ii): if $f \in W^{1,p}(U)$ and $F \in C^1(\mathbb R)$, $F' \in L^\infty(\mathbb R)$,
$F(0)=0$, then $F(f) \in W^{1,p}(U)$ and $F(f)_{x_i} = F'(f) f_{x_i}$ $\mathcal L^n$-a.e., for
$i = 1, \dots, n$. Remark (p. 153): if $\mathcal L^n(U) < \infty$, the condition $F(0)=0$ is
unnecessary. Theorem 4.4(iv): $Df = 0$ a.e. on $\{f = 0\}$. Quantifiers: for every $f$ and every such
$F$; the conclusion is membership plus an a.e. identity, with no constants. Weak derivatives are tested
against $C^1_c(U)$ (p. 143), and Definition 4.2 keeps functions, not classes.

## Source against note

The note generalizes the source in three ways and says so in its Fidelity section:

1. Setting: open $U$ is replaced by the normalized torus $\mathbb T^d$ (finite measure 1), so the
   Remark removes $F(0)=0$, as the note says. Torus Sobolev spaces are a setting allowed by plan.md
   section 14 ("Sobolev spaces live on ... the torus").
2. Nonlinearity: $C^1$ with bounded derivative is replaced by globally Lipschitz $G$, with $G'$ read as
   the totalized derivative (0 where $G$ is not differentiable). The Statement defines $G'_0$ explicitly,
   so the Statement is true as mathematics, not only by a Lean convention.
3. Exponent: $p = \infty$ is added, as plan.md section 14 ("Endpoints") asks.

Nothing is restricted or lost: the conclusion is the full chain rule, every coordinate, every $u$.

**Proof sketch of the generalization (my own).** Let $u \in W^{1,p}(\mathbb T^d)$, $1 \le p \le \infty$;
since $\mu(\mathbb T^d) = 1$, $u \in W^{1,1}$. $G$ is Lipschitz, so (Lebesgue/Rademacher in one variable)
$G$ is differentiable off a Lebesgue-null set $N$, with $|G'| \le K$. Mollify: $G_\varepsilon = G * \eta_\varepsilon$
is $C^1$, $|G_\varepsilon'| \le K$, $G_\varepsilon \to G$ uniformly and $G_\varepsilon' \to G'$ on
$\mathbb R \setminus N$. By the $C^1$ chain rule on a finite-measure domain, $D_i G_\varepsilon(u) = G_\varepsilon'(u) D_i u$.
On $u^{-1}(N)$, $D_i u = 0$ a.e. (the null-preimage locality, the companion target
`torus_gradient_eq_zero_on_null_preimage`; for a single point this is Theorem 4.4(iv)), so
$G_\varepsilon'(u) D_i u \to G'_0(u) D_i u$ a.e., dominated by $K|D_i u| \in L^1$. Values converge
uniformly. The weak identity passes to the limit, so $G(u) \in W^{1,1}$ with
$D_i G(u) = G'_0(u) D_i u$. Finally $|G(u)| \le |G(0)| + K|u|$ and $|G'_0(u) D_i u| \le K|D_i u|$ put
value and derivatives in $L^p$ for every $p \le \infty$, using finite measure for the constant. So the
general statement is true. On $u^{-1}(N)$ the choice $G'_0 = 0$ is harmless, since $D_i u = 0$ there a.e.:
any value of $G'$ on $N$ gives the same a.e. product.

## Note against Lean

Lean `AnalysisBase.Sobolev.torus_lipschitz_chain_rule`, challenge
`Challenges.AnalysisBase.Sobolev.TorusChainRule`: the same signature as the note's generated block.
`Torus.W1p d p` (`lean/AnalysisBase/Spec/Sobolev/Torus.lean`) is the closed submodule of
$L^p \times (L^p)^d$ cut out by $\int g_i \varphi + \int u\,\partial_i\varphi = 0$ for every smooth
$\mathbb Z^d$-periodic $\varphi$, which is the periodic weak derivative with the right sign
(`mem_weakGradientGraph_iff` identifies it with `HasWeakDeriv`). `Torus.value` and `Torus.gradient i`
are the projections. `torusMeasure d` is the product of normalized Haar measures on `UnitAddCircle`,
which is Lebesgue measure on the unit cell.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | source | the dimension $n$; $d = 0$ allowed, leaving only the value identity |
| `p : ℝ≥0∞` | source | the exponent |
| `[Fact (1 ≤ p)]` | ruled (plan.md section 14, Endpoints) | source has $1 \le p < \infty$; $p = \infty$ is added as section 14 asks, proved true in the sketch above |
| `u : Torus.W1p d p` | ruled (plan.md section 14, Sobolev spaces on the torus) | $f \in W^{1,p}(U)$ with $U$ replaced by the torus; sketch above |
| `Torus.W1p` membership: value class in $L^p$ | source | $f \in L^p$ |
| `Torus.W1p` membership: gradient classes in $L^p$ | source | $f_{x_i} \in L^p$ |
| `Torus.W1p` membership: weak identity against every `SmoothPeriodic d` test | ruled (plan.md section 14, Sobolev spaces on the torus) | periodic smooth tests replace $C^1_c(U)$ tests; this is the torus weak derivative |
| `G : ℝ → ℝ` | source | $F$ |
| `K : ℝ≥0` | ruled (plan.md section 14, Several sources: most general version) | Lipschitz constant replacing $\|F'\|_\infty$; sketch above |
| `hG : LipschitzWith K G` | ruled (plan.md section 14, Several sources: most general version) | generalizes $F \in C^1$, $F' \in L^\infty$; $F(0)=0$ dropped by the finite-measure Remark; sketch above |
| conclusion: `∃ v : Torus.W1p d p` | source | $F(f) \in W^{1,p}$ |
| conclusion: `Torus.value v =ᵐ G ∘ Torus.value u` | source | $v$ is $F(f)$ |
| conclusion: `∀ i, Torus.gradient i v =ᵐ deriv G (value u) * gradient i u` | source | $F(f)_{x_i} = F'(f) f_{x_i}$ a.e. |

Quantifiers, exponents and endpoints match the note: every $u$, every Lipschitz $G$, every $i$, a.e.
identities. The note's $G'_0$ is exactly `deriv G`.

**Constants and witnesses.** No constants. The witness $v$ is unique (`Torus.value_injective`), so
existence is the full membership claim.

## Vacuity, junk values, definitions

- Vacuity: hypotheses are satisfiable (`u = 0`, `G = id`, `K = 1`); nothing is assumed beyond
  Lipschitz continuity.
- Junk values: `deriv G` is 0 where $G$ is not differentiable. This does not make the identity vacuous
  or false: the nondifferentiability set is null and $D_i u = 0$ a.e. on its preimage. The Statement
  names this convention. Coercions of `Lp` classes to functions are representatives, and every
  identity is a.e., so the choice of representative is immaterial.
- Definitions: `W1p`, `value`, `gradient`, `torusMeasure`, `SmoothPeriodic` mean what their docstrings
  and notes say; the weak test has the integration-by-parts sign; `SmoothPeriodic` bundles genuine
  smoothness, so `partialDeriv` of a test is a true derivative.
- Readability: every hypothesis is standard ("$G$ is $K$-Lipschitz").
- Weak target: no; it is the full chain rule, stronger than the source's.
- Known traps: none apply (no density, duality or vector-valued target).

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
