# Claude audit: Sobolev-Restricted-To-Lines

Auditor: claude (anthropic), 15 December 2026. Fingerprint 2a6e09c2058d429201e2dede0d809d9f6a7b1455decebf9f324277909508f29b.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the source first, as if
the statement were new.

## Premises first (from the source)

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed. (2015), §4.9.2,
Theorem 4.21, printed pp. 189–190. Standing for §4.9: $1 \le p < \infty$ (Theorem 4.20's "Let
$1 \le p < \infty$", and the proof uses $f^\varepsilon \to f$ in $W^{1,p}_{loc}$); weak derivatives tested on
$C^1_c(\mathbb R^n)$.

- (i) If $f \in W^{1,p}_{loc}(\mathbb R^n)$, then for each $k = 1, \dots, n$ the functions
  $f^*_k(x', t) = f^*(x_1, \dots, x_{k-1}, t, x_{k+1}, \dots)$ are absolutely continuous in $t$ on compact
  subsets of $\mathbb R$ for $\mathcal L^{n-1}$-a.e. $x'$, and $(f^*_k)' \in L^p_{loc}(\mathbb R^n)$. The proof
  (step 1) shows $f_n'(t) = f_{x_n}(x', t)$ for a.e. $t$: the line derivative is the weak partial derivative.
- (ii) Conversely, if $f \in L^p_{loc}$, $f = g$ a.e., and for each $k$ the functions $g_k(x', t)$ are
  absolutely continuous in $t$ on compacts for a.e. $x'$ with $g_k' \in L^p_{loc}$, then
  $f \in W^{1,p}_{loc}$. The proof (step 2) works one direction at a time: $\int f\varphi_{x_k} = -\int g_k'\varphi$.

Quantifiers: every $f$; one representative ($f^*$, or $g$) for all directions; a.e. transverse point.

## Source against note

The note works with one coordinate $i$ and a prescribed candidate $g$ for $\partial_i u$, both in
$L^p_{loc}$, and states the equivalence of the weak identity for $\partial_i$ with the line properties of
some representative $v$ in direction $i$ for a.e. base point, with line derivative $g$. Its Fidelity
section says plainly what differs: a directional formulation, the representative may depend on $i$ and
is not identified with $f^*$, the base point ranges over $\mathbb R^n$ instead of $\mathbb R^{n-1}$, and
$p = \infty$ is the project's. Relative to the source: the forward direction assumes less (only the
$i$th weak derivative, not all of $W^{1,p}_{loc}$), the converse concludes the per-direction identity
that the source's step 2 proves; the identification with $f^*$ is lost, and said to be lost.

**Proof sketch (my own) that the directional statement is true, for $1 \le p \le \infty$.** Only
$L^1_{loc}$ is used. Split $x = (t, y)$ with $t$ the $i$th coordinate (a measure-preserving
permutation). ($\Rightarrow$) For a.e. $y$, $g(\cdot, y) \in L^1_{loc}(\mathbb R)$ (Fubini on compacts);
put $P(t,y) = \int_0^t g(s,y)\,ds$. Testing with $\varphi(t,y) = \alpha(t)\beta(y)$, $\alpha, \beta \in C^1_c$,
shows $w = u - P$ has $\int w(t,y)\alpha'(t)\,dt = 0$ for a.e. $y$, for a countable dense family of
$\alpha$, so $w(\cdot, y)$ is a.e. constant; set $c(y) = \int w(t,y)\rho(t)\,dt$ for a fixed $\rho \in C_c$
with $\int\rho = 1$ (measurable in $y$), and $v = c(y) + P(t,y)$. Then $u = v$ a.e., and for a.e. $y$,
$t \mapsto v(t,y)$ is absolutely continuous on compacts with derivative $g(t,y)$ for a.e. $t$. The line
properties are invariant under moving the base point along the line, so they hold for a.e. base point
$x \in \mathbb R^n$ (the bad set is $\{x : y(x) \in N\}$, null by Fubini). ($\Leftarrow$) For
$\varphi \in C^1_c$, Fubini and one-dimensional integration by parts on a.e. line give
$\int u\,\partial_i\varphi = \int v\,\partial_i\varphi = -\int g\varphi$. So the statement is true; the
exponent enters only through $L^p_{loc} \subset L^1_{loc}$, so $p = \infty$ holds too.

## Note against Lean

Lean `AnalysisBase.Sobolev.sobolev_restricted_to_lines`, challenge
`Challenges.AnalysisBase.Sobolev.SobolevLines` (`Challenges/AnalysisBase/Sobolev/SobolevLines.lean`),
the same signature as the note's generated block. Only Mathlib definitions occur.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `n : ℕ` | source | dimension |
| `p : ℝ≥0∞` | source | the exponent |
| `hp : 1 ≤ p` | ruled (plan.md section 14, Exponents) | source has $1 \le p < \infty$; $p = \infty$ added with reason, proved in the sketch |
| `i : Fin n` | source | the direction $k$ (forces $n \ge 1$) |
| `u g : EuclideanSpace ℝ (Fin n) → ℝ` | source | $f$ and its candidate weak partial derivative $f_{x_k}$ |
| `hu : ∀ K, IsCompact K → MemLp u p (volume.restrict K)` | source | $f \in L^p_{loc}$ |
| `hg : ∀ K, IsCompact K → MemLp g p (volume.restrict K)` | source | $f_{x_k} \in L^p_{loc}$ ((i)) and $g_k' \in L^p_{loc}$ ((ii)) |
| left side: weak identity for $\partial_i$ against $C^1_c$ tests | ruled (plan.md section 14, Several sources: weakest hypotheses) | the $k$th weak partial derivative alone, in place of full $W^{1,p}_{loc}$; sketch above |
| right side: `∃ v, u =ᵐ v` | source | the representative ($f^*$ in (i), $g$ in (ii)), not identified with $f^*$, as the note says |
| right side: a.e. `x`, `∀ a ≤ b`, `AbsolutelyContinuousOnInterval (fun t => v (x + t • e_i)) a b` | source | absolutely continuous in $t$ on compacts for a.e. line |
| right side: a.e. `x`, a.e. `t`, `HasDerivAt (fun s => v (x + s • e_i)) (g (x + t • e_i)) t` | source | line derivative equals $f_{x_k}$ (proof of (i), step 1) |

**Note against Lean, in detail.** `fderiv ℝ φ x (EuclideanSpace.single i 1)` is $\partial_i\varphi(x)$ for a
$C^1$ test, hence genuine. Both pairings are integrable (locally integrable against bounded compactly
supported), so true integrals. The quantifier is one a.e. set of base points $x \in \mathbb R^n$ outside of
which both line properties hold, matching the Statement; by the translation invariance noted above it
is equivalent to the source's a.e. transverse point. Exponents and endpoints match the Statement.

**Constants and witnesses.** No constants. $v$ is existential and may depend on $i$, as stated.

## Vacuity, junk values, definitions

- Vacuity: satisfiable ($u = g = 0$; or $u(x) = \sin x_i$, $g(x) = \cos x_i$).
- Junk values: none occur on the hypotheses, as above.
- Definitions: only Mathlib's (`AbsolutelyContinuousOnInterval` is absolute continuity on `uIcc a b`).
- Readability: standard.
- Weak target: a directional form; it does not stand in for the source's common-representative theorem,
  and the Fidelity section says so.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
