# Claude audit: Torus-Sobolev-Bounded-Product

Auditor: claude (anthropic), 15 December 2026. Fingerprint 825746840e544e22620a05772cd3fc03aefc812be26d10c7a326a6de9f808a6e.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the sources first, as if
the statement were new.

## Premises first (from the sources)

- Evans and Gariepy (2015), §4.2.2, printed p. 153. Standing: $U \subset \mathbb R^n$ open, and
  "Assume $1 \le p < \infty$". Theorem 4.4(i): if $f, g \in W^{1,p}(U) \cap L^\infty(U)$, then
  $fg \in W^{1,p}(U) \cap L^\infty(U)$ and $(fg)_{x_i} = f_{x_i} g + f g_{x_i}$ $\mathcal L^n$-a.e., for
  $i = 1, \dots, n$.
- Brezis (2011), §9.1, Proposition 9.4, printed p. 269: $\Omega \subset \mathbb R^N$ open (standing),
  $u, v \in W^{1,p}(\Omega) \cap L^\infty(\Omega)$ with $1 \le p \le \infty$. Then
  $uv \in W^{1,p}(\Omega) \cap L^\infty(\Omega)$ and $\partial_i(uv) = (\partial_i u) v + u\, \partial_i v$,
  $i = 1, \dots, N$. The proof reduces $p = \infty$ to finite $p$.

Quantifiers: for all $u, v$ in the space with essentially bounded values; conclusion membership of the
product in $W^{1,p} \cap L^\infty$ plus an a.e. identity; no constants.

## Source against note

The note states Brezis's Proposition 9.4 (including $p = \infty$) on the normalized torus instead of an
open set: the same hypotheses ($W^{1,p}$ and values in $L^\infty$), the same conclusions (product in
$W^{1,p}$, in $L^\infty$, Leibniz rule a.e. for every coordinate). Nothing is restricted or lost; the
only change is the domain, a setting allowed by plan.md section 14.

**Proof sketch on the torus (my own).** Since $\mu(\mathbb T^d)=1$, $u, v \in W^{1,1}$. Mollify $v$
periodically: $v_k = \eta_{1/k} * v$ is smooth periodic, $\|v_k\|_\infty \le \|v\|_\infty$,
$v_k \to v$ and $\partial_i v_k \to \partial_i v$ in $L^1$, and a.e. along a subsequence. The smooth
multiplier rule gives $\partial_i(u v_k) = v_k \partial_i u + u\, \partial_i v_k$. As $k \to \infty$,
$u v_k \to uv$ in $L^1$ (dominated by $\|v\|_\infty |u|$), $v_k \partial_i u \to v\, \partial_i u$ in
$L^1$ (dominated), and $u\, \partial_i v_k \to u\, \partial_i v$ in $L^1$ since $u \in L^\infty$. The
weak identity passes to the limit, so $uv \in W^{1,1}$ with the Leibniz derivative. Then
$|uv| \le \|u\|_\infty \|v\|_\infty$ and $|u \partial_i v + v \partial_i u| \le \|u\|_\infty |\partial_i v| + \|v\|_\infty |\partial_i u|$
put value and derivatives in $L^p$ for every $p \in [1, \infty]$. True.

## Note against Lean

Lean `AnalysisBase.Sobolev.torus_sobolev_bounded_product`, challenge
`Challenges.AnalysisBase.Sobolev.TorusProducts`: the same signature as the note's generated block.
`Torus.W1p d p` (`lean/AnalysisBase/Spec/Sobolev/Torus.lean`) is the closed submodule of
$L^p \times (L^p)^d$ cut out by $\int g_i \varphi + \int u\, \partial_i \varphi = 0$ for every smooth
$\mathbb Z^d$-periodic test $\varphi$; `value`, `gradient i` are the projections; `torusMeasure d` is
the normalized Haar (unit-cell Lebesgue) measure.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | source | the dimension $N$; $d = 0$ leaves only the value claims |
| `p : ℝ≥0∞` | source | the exponent |
| `[Fact (1 ≤ p)]` | source | $1 \le p \le \infty$, as in Brezis |
| `u v : Torus.W1p d p` | ruled (plan.md section 14, Sobolev spaces on the torus) | $u, v \in W^{1,p}(\Omega)$ with $\Omega$ replaced by the torus; sketch above |
| `Torus.W1p` membership: value and gradient classes in $L^p$ | source | definition of $W^{1,p}$ |
| `Torus.W1p` membership: weak identity against every `SmoothPeriodic d` test | ruled (plan.md section 14, Sobolev spaces on the torus) | periodic smooth tests replace $C_c^1$ tests |
| `hu : MemLp (Torus.value u) ⊤ (torusMeasure d)` | source | $u \in L^\infty$ |
| `hv : MemLp (Torus.value v) ⊤ (torusMeasure d)` | source | $v \in L^\infty$ |
| conclusion `∃ w : Torus.W1p d p` | source | $uv \in W^{1,p}$ |
| conclusion `MemLp (Torus.value w) ⊤` | source | $uv \in L^\infty$ |
| conclusion `Torus.value w =ᵐ value u * value v` | source | $w$ is $uv$ |
| conclusion `∀ i, gradient i w =ᵐ value u * gradient i v + value v * gradient i u` | source | Leibniz rule a.e. |

Quantifiers, the exponent range with both endpoints, and every coordinate match the note.

**Constants and witnesses.** None; the witness $w$ is unique by `Torus.value_injective`.

## Vacuity, junk values, definitions

- Vacuity: satisfiable, e.g. constants (`Torus.const`), which are bounded.
- Junk values: none. No `deriv`, no integral, no division; `Lp` coercions are representatives and
  every identity is a.e. `MemLp _ ⊤` is genuine essential boundedness of the value class, not of the
  gradients.
- Definitions: as their docstrings and notes say; the weak test has the integration-by-parts sign.
- Readability: standard ($u, v \in W^{1,p} \cap L^\infty$).
- Weak target: no; the full product rule, with $L^\infty$ in the conclusion.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
