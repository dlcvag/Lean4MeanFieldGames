# Claude audit: Hilbert-Schmidt-Compact

Auditor: claude (anthropic), 4 December 2026. Fingerprint c1b6ba27adb854ee2eacf5fad38a9eb92103261b36d1b833d4e21a603a39e6cc.

## Premises first (written before reading the Lean or the challenge)

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Chapter 6, Comment 2 and
Theorem 6.12 (`literature/books/foundations/Brezis2011.pdf`).

- Standing convention (Chapter 4): $\Omega$ is a $\sigma$-finite measure space, functions real valued;
  $L^2(\Omega)$ the real Hilbert space.
- Comment 2: $H$ a separable Hilbert space; $T \in \mathcal L(H)$ is Hilbert–Schmidt if for some
  Hilbert basis $(e_n)$, $\|T\|_{HS}^2 = \sum |Te_n|^2 < \infty$; this is independent of the basis, and
  every Hilbert–Schmidt operator is compact.
- Theorem 6.12: $H = L^2(\Omega)$, $K \in L^2(\Omega \times \Omega)$ (product measure). Then
  $u \mapsto (Ku)(x) = \int_\Omega K(x,y)u(y)\,dy$ is a Hilbert–Schmidt operator. Conversely every
  Hilbert–Schmidt operator on $L^2(\Omega)$ has this form with a unique $K$.
- Quantifiers: for every $\sigma$-finite $\Omega$ and every $K \in L^2$: the operator is bounded,
  Hilbert–Schmidt (so compact). Standard companion fact: $\|T_K\| \le \|T_K\|_{HS} = \|K\|_{L^2}$.

## Source against note

The note's setting, a $\sigma$-finite measure space with real scalars, is Brezis's standing Chapter 4
convention, so nothing is generalized in the hypotheses. The note states the forward direction of
Theorem 6.12 only: the Statement claims nothing about the converse, the Fidelity section says plainly
what Theorem 6.12 states (both directions and uniqueness of $K$), that this note proves less, and that
it does not count as the source's theorem. That is the stepping-stone ruling of plan.md section 7
("Restricted statements and project lemmas"). The note's Statement is true as written; its title,
"Compactness of Hilbert–Schmidt integral operators", names the forward claim and not the
characterization, so the note does not present itself as the full theorem.

The conclusions go a little beyond the theorem's printed text: the bound $\|T\| \le \|K\|_{L^2}$ (the
standard companion bound, implied by $\|T\| \le \|T\|_{HS} = \|K\|_2$), compactness (Comment 2: every
Hilbert–Schmidt operator is compact), and the summability of $\sum_i \|Tb_i\|^2$ for *every* Hilbert
basis, with no separability. Strengthening a conclusion is allowed provided it is true; my sketch below
checks the last one, which is the only one not literally in the source.

## Note against Lean

The note, the challenge `Challenges.AnalysisBase.FunctionalAnalysis.SpectralCompact` and the Lean
statement agree verbatim.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `Ω : Type*`, `[MeasurableSpace Ω]` | typing | the measurable space |
| `μ : Measure Ω` | standing | the measure of Brezis's $\Omega$ |
| `[SigmaFinite μ]` | standing | Brezis Chapter 4: "$\Omega$ denotes a $\sigma$-finite measure space" |
| `K : Ω × Ω → ℝ` | source | the kernel, real valued |
| `hK : MemLp K 2 (μ.prod μ)` | source | $K \in L^2(\Omega \times \Omega)$ for the product measure |
| conclusion: `T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` with `T u =ᵐ ∫ K(x,y) u(y) dμ(y)` | source | the integral operator of Theorem 6.12, bounded |
| conclusion: `‖T‖ ≤ ‖hK.toLp K‖` | source | $\|T\| \le \|T\|_{HS} = \|K\|_2$, standard part of the theorem's proof |
| conclusion: `IsCompactOperator T` | source | Comment 2 |
| conclusion: `∀ w (b : HilbertBasis w ℝ (Lp ℝ 2 μ)), Summable (‖T (b i)‖ ^ 2)` | source | Hilbert–Schmidt property; holds for every basis (sketch below) |

**Junk values.** The integral `∫ y, K (x, y) * u y ∂μ` is 0 at $x$ where $y \mapsto K(x,y)u(y)$ is
not integrable, but the formula is required only $\mu$-a.e., and by Tonelli
$\int\!\!\int |K|^2 < \infty$ gives $K(x,\cdot) \in L^2(\mu)$ for a.e. $x$, hence
$K(x,\cdot)u \in L^1(\mu)$ by Cauchy–Schwarz for a.e. $x$. So the a.e. formula is the genuine integral
operator, and it determines $T$ uniquely. `Summable` of a nonnegative real family is finiteness of
the sum, so it is not a junk zero.

**Proof sketch for the strengthened conclusion.** For a Hilbert basis $(b_i)_{i\in w}$ and a.e. $x$,
$(Tb_i)(x) = \langle K(x,\cdot), b_i\rangle$. For each finite $F \subseteq w$, Bessel's inequality and
Tonelli give $\sum_{i\in F}\|Tb_i\|^2 = \int \sum_{i \in F} |\langle K(x,\cdot), b_i\rangle|^2\,d\mu(x)
\le \int \|K(x,\cdot)\|^2 d\mu(x) = \|K\|_2^2$. The finite partial sums of a nonnegative family are
bounded, so it is summable, whatever the cardinality of $w$. Compactness: $T$ is the operator-norm limit
of finite-rank operators (truncate an $L^2$ approximation of $K$ by finite sums of products
$\phi_j(x)\psi_j(y)$), so it is compact. The statement is true.

**Constants and witnesses.** The only constant is 1 in $\|T\| \le \|K\|_2$, absolute, as in the source.
$T$ depends on $K$ and $\mu$ only.

**Vacuity.** Satisfiable: $\Omega$ a point with Dirac measure and $K = 0$, or $\Omega = [0,1]$ with
Lebesgue measure and $K = 1$.

**Definitions.** Mathlib's `Lp`, `MemLp`, `IsCompactOperator`, `HilbertBasis`, `Summable` only.

**Mechanical warnings.** `mfg.py coherence` prints no warning for this statement.

**Readability and weak target.** Every hypothesis is standard. The note is the forward half of
Theorem 6.12 and says so; the converse is left as an open inventory row, which is the stepping-stone
ruling, not a lemma passed off as the theorem.

**Known traps.** None applies: no `HasCompactSupport`, no $L^\infty$ duality, scalar target.

Verdict: PASS
