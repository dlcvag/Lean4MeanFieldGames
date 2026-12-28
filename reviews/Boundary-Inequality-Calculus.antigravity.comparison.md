# Fidelity audit of `Boundary-Inequality-Calculus`

## Premises from the source

- **Gilbarg and Trudinger (2001), §8.1, p. 179**:
  - Standing setting: $\Omega \subseteq \mathbb{R}^n$ is a domain (open set), $u \in W^{1,2}(\Omega)$.
  - Definition: $u \le 0$ on $\partial\Omega$ in the sense of $W^{1,2}(\Omega)$ means $u^+ = \max(u, 0) \in W_0^{1,2}(\Omega)$, and $u \le k$ on $\partial\Omega$ means $(u - k)^+ \in W_0^{1,2}(\Omega)$.
  - Gilbarg and Trudinger state that "other definitions of inequality at $\partial\Omega$ follow naturally" without listing the algebraic/order calculus rules explicitly. This note is a `project-lemma` stating the basic calculus of the localized relation `BoundaryLEOn` ($u \le k$ on $\partial\Omega \cap B$ in the sense of $W^{1,p}(\Omega)$) for $1 \le p \le \infty$ (with $p < \infty$ where the $p = \infty$ endpoint fails).

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type u_1}` with `[MeasurableSpace E]`, `[NormedAddCommGroup E]`, `[InnerProductSpace ℝ E]`, `[FiniteDimensional ℝ E]`, `[BorelSpace E]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, "owner ruling on the setting of the TauCeti Sobolev spaces"): permits any finite-dimensional real inner-product space `E`. |
| `{mu : Measure E}`, `[mu.IsAddHaarMeasure]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, same owner ruling): permits any additive Haar measure `mu`. |
| `{Omega : Opens E}` | `source` | Open set $\Omega$. |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `ruled` | `plan.md` section 14 ("Exponents", "Endpoints"): generalizes Gilbarg–Trudinger's $p = 2$ to $1 \le p \le \infty$; see proof sketch below. |
| `(hp : p ≠ ⊤)` in `of_ae_le`, `add`, `mono`, `boundaryLEOn_of_subset` | `ruled` | `plan.md` section 14 ("Endpoints"): each of these four statements fails at $p = \infty$ because $W_0^{1,\infty}(\Omega)$ is the $W^{1,\infty}$-closure of $C_c^\infty(\Omega)$ and contains only $C^1$ functions, whereas pointwise truncations/sums can introduce corners (for `add`, take $\phi \in C_c^\infty((-1,1))$ with $\phi \ge 0$, $\phi(0)=3$, $k=0$ and $v(x)=x$, $l=2$ on $(-2,2)$: $(\phi + x - 2)^+$ has a corner). Omitted in `smul` and `boundaryLEOn_univ_iff`, which hold at $p = \infty$. |
| `{u v : W1p mu Omega p}` | `source` | Sobolev functions $u, v \in W^{1,p}(\Omega)$. |
| `{k l : ℝ}`, `{c : ℝ}` | `source` | Real levels $k, l$ and scalar $c$. |
| `{B B' : Opens E}` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, "the portion `B` in `BoundaryLEOn` becomes open"): open sets defining relatively open boundary portions $\partial\Omega \cap B$. |
| `(huv : ∀ᵐ x ∂mu.restrict Omega, value u x ≤ value v x)` in `of_ae_le` | `source` | Almost-everywhere comparison $u \le v$ in $\Omega$. |
| `(hu : BoundaryLEOn u k B)`, `(hv : BoundaryLEOn v l B)` | `source` | Boundary-inequality hypotheses on $\partial\Omega \cap B$. |
| `(hc : 0 ≤ c)` in `smul` | `source` | Nonnegativity of scalar multiple $c \ge 0$. |
| `(hkl : k ≤ l)`, `(hB : B' ≤ B)` in `mono` | `source` | Monotonicity in level and open portion. |
| `(hB : B ≤ Omega)` in `boundaryLEOn_of_subset` | `source` | Interior condition $B \subseteq \Omega$. |
| `(hOmega : Bornology.IsBounded (Omega : Set E))` in `boundaryLEOn_univ_iff` | `source` | Boundedness of $\Omega$, needed to obtain a smooth compactly supported cutoff equal to $1$ on $\overline{\Omega}$. |

## Proof sketch for the `plan.md` section 14 generalization ($1 \le p \le \infty$)

For any $1 \le p < \infty$, `W1p0` domination holds (if $|u| \le v$ a.e. with $v \in W_0^{1,p}(\Omega)$ and $u \in W^{1,p}(\Omega)$, approximating $v$ by $\phi_m \in C_c^\infty(\Omega)$ and truncating $u$ by $\max(-\phi_m^+, \min(u, \phi_m^+))$ yields $W_0^{1,p}$ approximants converging to $u$ in $W^{1,p}$). Since $\zeta (u - k)^+$ belongs to $W^{1,p}(\Omega)$ for every $\zeta \in C_c^\infty(B)$ (writing $\zeta(u-k)^+ = \zeta(u - k\chi)^+$ with $\chi \in C_c^\infty(E)$ equal to $1$ on $\operatorname{supp}\zeta$), the pointwise inequalities $0 \le \zeta(u-k)^+ \le \zeta(v-k)^+$, $\zeta(u+v-k-l)^+ \le \zeta(u-k)^+ + \zeta(v-l)^+$, and $\zeta(u-l)^+ \le \zeta(u-k)^+$ give items 1, 2, and 4 for all $1 \le p < \infty$. Item 5 holds for $1 \le p < \infty$ since $\operatorname{supp}(\zeta(u-k)^+) \Subset \Omega$ so mollification gives $C_c^\infty(\Omega)$ approximants in $W^{1,p}$. Items 3 and 6 hold for all $1 \le p \le \infty$ directly by linearity of $W_0^{1,p}(\Omega)$ and stability under multiplication by $C_c^\infty(E)$ functions (choosing $\zeta \equiv 1$ on $\overline{\Omega}$ when $\Omega$ is bounded).

## Theorem verdicts (constants and witnesses)

None of the six theorems assert an existential constant; they are pure implications/equivalences preserving `BoundaryLEOn` and `BoundaryLE`.

## Source vs. note vs. Lean

- Source against note: The note clearly identifies itself as a `project-lemma` extending Gilbarg–Trudinger §8.1, states all six items accurately, and explains the $p < \infty$ restriction with counterexamples in the Fidelity section.
- Note against Lean: All six declarations (`of_ae_le`, `add`, `smul`, `mono`, `boundaryLEOn_of_subset`, `boundaryLEOn_univ_iff`) match the note's Statement and `Challenges.AnalysisBase.Sobolev.BoundaryInequality` exactly.
- Vacuity / junk values: Non-vacuous (e.g. $u = v = 0$, $k = l = 0$, $c = 1$). No junk values (`max (u - k) 0` is total; `value` is the $L^p$ equivalence class representative, and `=ᵐ` is representative-independent).

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure and no missing links for `Boundary-Inequality-Calculus`. (It prints a task-lease warning `SOBOLEV-BOUNDARY-INEQUALITY is lease lapsed`, unrelated to statement fidelity.)

Verdict: PASS
