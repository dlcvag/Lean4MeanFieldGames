# Fidelity audit of `Boundary-Inequality-Sobolev-Sense`

## Premises from the source

- **Gilbarg and Trudinger (2001), §8.1, p. 179**:
  - Standing setting: $\Omega \subseteq \mathbb{R}^n$ is a domain (open set), $u \in W^{1,2}(\Omega)$.
  - Definition: $u \le 0$ on $\partial\Omega$ in the sense of $W^{1,2}(\Omega)$ means $u^+ = \max(u, 0) \in W_0^{1,2}(\Omega)$; $u \le k$ on $\partial\Omega$ means $(u - k)^+ \in W_0^{1,2}(\Omega)$.
- **Gilbarg and Trudinger (2001), §8.10, p. 202**:
  - For $T \subseteq \overline{\Omega}$ and $u \in W^{1,2}(\Omega)$, $u \le 0$ on $T$ in the sense of $W^{1,2}(\Omega)$ means $u^+$ is the limit in $W^{1,2}(\Omega)$ of a sequence in $C_0^1(\overline{\Omega} \setminus T)$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` with `[MeasurableSpace E]`, `[NormedAddCommGroup E]`, `[InnerProductSpace ℝ E]`, `[FiniteDimensional ℝ E]`, `[BorelSpace E]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, "owner ruling on the setting of the TauCeti Sobolev spaces"): permits any finite-dimensional real inner-product space `E`. |
| `{mu : Measure E}`, `[mu.IsAddHaarMeasure]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, same owner ruling): permits any additive Haar measure `mu`. |
| `{Omega : Opens E}` | `source` | Open set $\Omega$. |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `ruled` | `plan.md` section 14 ("Exponents"): generalizes $p = 2$ to $1 \le p \le \infty$; the note explicitly states that the boundary reading holds for $1 \le p < \infty$ and records the $p = \infty$ behaviour honestly. |
| `(u : W1p mu Omega p)` | `source` | Sobolev function $u \in W^{1,p}(\Omega)$. |
| `(k : ℝ)` | `source` | Real level $k$. |
| `(B : Opens E)` in `BoundaryLEOn` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, "the portion `B` in `BoundaryLEOn` becomes open"): open set determining the relatively open portion $\partial\Omega \cap B$. |

## Proof sketch for the `plan.md` section 14 generalization

For $1 \le p < \infty$, $W_0^{1,p}(\Omega)$ is the $W^{1,p}$-closure of $C_c^\infty(\Omega)$, so requiring $(u - k)^+ \in W_0^{1,p}(\Omega)$ (globally) or $\zeta(u - k)^+ \in W_0^{1,p}(\Omega)$ for all $\zeta \in C_c^\infty(B)$ with $\zeta \ge 0$ (locally on $\partial\Omega \cap B$) is well-posed for every $1 \le p < \infty$ and agrees with the pointwise boundary inequality for continuous functions on $\overline{\Omega}$ (and with the trace inequality on bounded Lipschitz domains, as proved in `Lipschitz-Domain-Trace-Boundary-Inequality`). At $p = \infty$, the predicates remain well-defined `Prop`s, and the note explicitly states that they carry no boundary-only reading there.

## Definition verdicts

- **Body:** Accurate. `BoundaryLE` asks for $w \in W_0^{1,p}(\Omega)$ with `value w =ᵐ[mu.restrict Omega] fun x => max (value u x - k) 0`. `BoundaryLEOn` asks that for every smooth compactly supported $\zeta \ge 0$ with `tsupport ζ ⊆ B`, there exists $w \in W_0^{1,p}(\Omega)$ with `value w =ᵐ[mu.restrict Omega] fun x => ζ x * max (value u x - k) 0`.
- **Carrier / type:** Both are `Prop`-valued predicates on `W1p mu Omega p` (and `k : ℝ`, `B : Opens E`).
- **Representative independence:** Completely independent of representatives: `TauCeti.W1p.value` is an $L^p$ equivalence class and the definitions use `=ᵐ[mu.restrict Omega]`.
- **Characterization:** For $1 \le p < \infty$, `BoundaryLE` characterizes Gilbarg–Trudinger §8.1 (for bounded $\Omega$ or $k \ge 0$; the infinity condition on unbounded $\Omega$ with $k < 0$ is explicitly noted), and `BoundaryLEOn` characterizes $u \le k$ on the relatively open portion $\partial\Omega \cap B$ in the cut-off Sobolev sense (with the distinction from §8.10's arbitrary-set definition explicitly noted). For $p = \infty$, the note explicitly disclaims the boundary-only reading and gives the tent counterexample.
- **Arbitrary choices:** None. No `Classical.choose` or junk values appear.

## Source vs. note vs. Lean

- Source against note: All divergences from Gilbarg–Trudinger §8.1 and §8.10 ($p \ne 2$, $p = \infty$ behaviour, unbounded $\Omega$ with $k < 0$, open $B$ cut-off form vs. §8.10 approximation on arbitrary $T$) are explicitly stated in the Statement, Behaviour, and Fidelity sections.
- Note against Lean: Both `BoundaryLE` and `BoundaryLEOn` match the note's Statement verbatim.
- Vacuity: Non-vacuous ($u = 0, k = 0$ satisfies both; $u = 1, k = 0$ on a nonempty bounded open set fails `BoundaryLE`).

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `Boundary-Inequality-Sobolev-Sense`.

Verdict: PASS
