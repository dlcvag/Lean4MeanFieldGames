# Audit comparison: Lipschitz-Domain-Integration-By-Parts

Verdict: PASS

## Source reconstruction

- **Sources:** Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed. (2015), §4.3, Theorem 4.6(ii) (p. 156); Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.2, Theorem 2.
- **What the sources state:** Evans (2010), Appendix C.2, Theorem 2 gives the integration-by-parts formula on a bounded open set $U \subseteq \mathbb{R}^d$ with smooth (here Lipschitz) boundary for $u, v \in C^1(\overline{U})$:
  $$\int_U u_{x_i} v \, dx = -\int_U u v_{x_i} \, dx + \int_{\partial U} u v \nu_i \, dS.$$
  Evans and Gariepy (2015), §4.3, Theorem 4.6(ii) extends this to Sobolev functions $f \in W^{1,p}(U)$ ($1 \le p < \infty$) paired with $\varphi \in C^1(\mathbb{R}^d; \mathbb{R}^d)$ via the boundary trace operator $T$:
  $$\int_U f \, \operatorname{div} \varphi \, dx = -\int_U Df \cdot \varphi \, dx + \int_{\partial U} (\varphi \cdot \nu) \, Tf \, d\mathcal{H}^{d-1}.$$
- **Scope of this note:** The note states the standard Sobolev generalization for any conjugate exponents $1 \le p, q \le \infty$ ($\frac{1}{p} + \frac{1}{q} = 1$), $u \in W^{1,p}(\Omega)$, $v \in W^{1,q}(\Omega)$ on a bounded open Lipschitz domain $\Omega \subseteq \mathbb{R}^{n+1}$ with surface measure $\sigma = \mathcal{H}^n \llcorner \partial\Omega$, outward unit normal $\nu$, and trace operators $T, S$: all three integrands $(\partial_i u) v$, $u \partial_i v$, and $(Tu)(Sv)\nu_i$ are integrable, and
  $$\int_\Omega (\partial_i u)\, v \, dx = -\int_\Omega u \, \partial_i v \, dx + \int_{\partial\Omega} (Tu)(Sv) \nu_i \, d\sigma.$$
  This includes the endpoint pairs $(1, \infty)$ and $(\infty, 1)$ without additional hypotheses beyond conjugacy.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | ruled | Ambient space `Ambient (n + 1)` (`ℝ^(n+1)`, dimension at least 1) per `plan.md` section 14 (explicit Euclidean setting for Sobolev spaces and PDE) and note statement. |
| `{Ω : Opens (Ambient (n + 1))}` | source | Open subset $\Omega \subseteq \mathbb{R}^{n+1}$ of the integration-by-parts formula. |
| `(hb : Bornology.IsBounded ↑Ω)` | source | Boundedness of $\Omega$, required in Evans (Appendix C.2, Theorem 2) and Evans–Gariepy (§4.3, Theorem 4.6). |
| `(hΩ : HasLipschitzBoundary ↑Ω)` | source | Lipschitz boundary regularity of $\Omega$ (Evans–Gariepy §4.3). |
| `{ν : Ambient (n + 1) → Ambient (n + 1)}` | source | Outward unit normal vector field on $\partial\Omega$. |
| `(hν : IsOutwardNormal ↑Ω ν)` | source | Specifies that $\nu$ is an outward unit normal to $\Omega$ (existence proved separately in `Lipschitz-Domain-Outward-Normal`). |
| `{p q : ℝ≥0∞}` | source | Integrability exponents in $[1, \infty]$. |
| `[Fact (1 ≤ p)]` | typing | Required by Mathlib's `Lp` and TauCeti's `W1p` type signatures; already implied by `p.HolderConjugate q`. |
| `[Fact (1 ≤ q)]` | typing | Required by Mathlib's `Lp` and TauCeti's `W1p` type signatures; already implied by `p.HolderConjugate q`. |
| `[p.HolderConjugate q]` | source | Conjugate exponent condition $1/p + 1/q = 1$ for $1 \le p, q \le \infty$. |
| `{T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure ↑Ω)}` | source | Bounded linear trace operator on $W^{1,p}(\Omega)$ (existence proved in `Lipschitz-Domain-Trace` and `Lipschitz-Domain-Trace-Top`). |
| `(hT : IsBoundaryTrace Ω p T)` | source | Trace property: $Tu = u$ a.e. on $\partial\Omega$ when $u$ agrees a.e. on $\Omega$ with a function continuous on $\overline{\Omega}$. |
| `{S : W1p volume Ω q →L[ℝ] Lp ℝ q (boundaryMeasure ↑Ω)}` | source | Bounded linear trace operator on $W^{1,q}(\Omega)$. |
| `(hS : IsBoundaryTrace Ω q S)` | source | Trace property for $S$ on $W^{1,q}(\Omega)$. |
| `(u : W1p volume Ω p)` | source | First Sobolev function $u \in W^{1,p}(\Omega)$. |
| `(v : W1p volume Ω q)` | source | Second Sobolev function $v \in W^{1,q}(\Omega)$. |
| `(i : Fin (n + 1))` | source | Coordinate index $i \in \{1, \dots, n+1\}$. |

## Statement and non-vacuity check

- **Note vs. Lean/Challenge:** `AnalysisBase.Sobolev.integral_gradient_mul_value_eq` in `Challenges/AnalysisBase/Sobolev/LipschitzGreen.lean` matches the generated signature in `vault/AnalysisBase/Sobolev/Lipschitz-Domain-Integration-By-Parts.md` verbatim.
- **Conclusion:** Asserts four conjuncts: (1) integrability of $(\partial_i u) v$ on $\Omega$ (`volume.restrict Ω`), (2) integrability of $u (\partial_i v)$ on $\Omega$, (3) integrability of $(Tu)(Sv)\nu_i$ with respect to `boundaryMeasure Ω`, and (4) the exact integration-by-parts identity
  $$\int_\Omega (\partial_i u)\, v \, dx = -\int_\Omega u \, \partial_i v \, dx + \int_{\partial\Omega} (Tu)(Sv)\nu_i \, d\sigma.$$
- **Non-vacuity:** Explicit integrability of all three integrands prevents Bochner-integral default-to-zero degeneracy. Hypotheses `hν`, `hT`, `hS` are inhabited on every bounded Lipschitz domain by companion theorems (`Lipschitz-Domain-Outward-Normal`, `Lipschitz-Domain-Trace`, `Lipschitz-Domain-Trace-Top`).
- **Fidelity section:** Accurately documents that neither source states the full $(p, q)$ Sobolev-Sobolev version directly, cites the exact theorems in Evans–Gariepy (§4.3, Theorem 4.6(ii)) and Evans (Appendix C.2, Theorem 2), and notes that the endpoint pairs $(1, \infty)$ and $(\infty, 1)$ require no extra hypothesis.

## Verdict

Theorem verdict: **PASS**. The formal statement faithfully captures integration by parts with traces on bounded Lipschitz domains for all conjugate pairs $1 \le p, q \le \infty$, with no excess hypotheses and explicit integrability guarantees.
