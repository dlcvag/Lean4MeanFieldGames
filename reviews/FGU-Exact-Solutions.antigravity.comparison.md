Verdict: PASS

# Audit comparison: `FGU-Exact-Solutions`

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Solutions.md`
- **Lean declarations:** `StationaryMFGExact.IsStrongSolution`, `.mk`, `StationaryMFGExact.IsWeakSolution`, `.mk`
- **File:** `examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean:168-205` (and `Spec/Exact.lean`)
- **Source:** `ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Definition `def:strong` (lines 261–276) and Definition `def:weak` (lines 286–302)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

- **Strong solution (`def:strong`, lines 261–276):** Assuming `(H1)`, `(H2)`, `(H3)`, and measurable `V`, $(m, u) \in L^1(\mathbb{T}^d) \times W^{1,1}(\mathbb{T}^d)$ is a strong solution if $m \ge 0$, $m D_p H(x, Du, m) \in L^1(\mathbb{T}^d; \mathbb{R}^d)$ (interpreted via `(H3)` at $m = 0$), $u + H(x, Du, m) - V(x) \le 0$ a.e. in $\mathbb{T}^d$ with equality a.e. on $\{m > 0\}$ (via `(H2)` at $m = 0$), and $\int_{\mathbb{T}^d} [(m - 1)\varphi + m D_p H(x, Du, m) \cdot D\varphi]\,dx = 0$ for all $\varphi \in C^\infty(\mathbb{T}^d)$.
- **Weak solution (`def:weak`, lines 286–302):** Assuming `onH.monotone` and measurable `V`, $(m, u) \in L^1(\mathbb{T}^d) \times W^{1,1}(\mathbb{T}^d)$ is a weak solution if $m \ge 0$ and for every $(\mu, \upsilon) \in L^\infty(\mathbb{T}^d) \times W^{1,\infty}(\mathbb{T}^d)$ with $\operatorname{ess\,inf} \mu > 0$,
  $$0 \le \int_{\mathbb{T}^d} \bigl[(-\upsilon - H(x, D\upsilon, \mu) + V(x))(\mu - m) + \mu D_p H(x, D\upsilon, \mu) \cdot (D\upsilon - Du) + (\mu - 1)(\upsilon - u)\bigr]\,dx.$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (both) | ruled (plan.md section 14) | Arbitrary dimension `d ∈ ℕ`, including `d = 0` |
| `(V : Field d)`, `(H : ...)`, `(DpH : ...)` (both) | source | Data `V, H, D_p H` (data assumptions `(H1)–(H3)` / `onH.monotone` / measurability of `V` are assumed at use sites, as documented in `## Fidelity`) |
| `(m u : Field d)`, `(Du : Gradient d)` (both) | source | Candidate density, value function, and weak gradient |
| `IsStrongSolution.density_integrable` | source | `m ∈ L^1(Q)` (`def:strong`) |
| `IsStrongSolution.value_sobolev` | source | `u ∈ W^{1,1}(𝕋^d)` with weak gradient `Du` (`def:strong`) |
| `IsStrongSolution.density_nonneg` | source | `m ≥ 0` a.e. (`def:strong`) |
| `IsStrongSolution.flux_integrable` | source | `J(x, Du, m) ∈ L^1(Q; ℝ^d)` (`def:strong`) |
| `IsStrongSolution.hamilton_jacobi_le` | source | `extendedH H x (Du x) (m x) ≤ V x - u x` in `WithTop ℝ` a.e. (`eq:def:hjb-strong`) |
| `IsStrongSolution.hamilton_jacobi_eq` | source | Equality in `WithTop ℝ` a.e. on `{m > 0}` (`eq:def:hjb-strong`) |
| `IsStrongSolution.transport` | source | Weak transport equation against every `φ ∈ SmoothPeriodic d` (`def:transport-strong`) |
| `IsWeakSolution.density_integrable` | source | `m ∈ L^1(Q)` (`def:weak`) |
| `IsWeakSolution.value_sobolev` | source | `u ∈ W^{1,1}(𝕋^d)` with weak gradient `Du` (`def:weak`) |
| `IsWeakSolution.density_nonneg` | source | `m ≥ 0` a.e. (`def:weak`) |
| `IsWeakSolution.variational` (`μ`, `υ`, `Dυ`, `MemLp μ ⊤`, positive `ess inf`, `HasSobolevGradient ⊤ υ Dυ`) | ruled (docs/SPEC_CHANGES.md, 4 Nov 2026 & 26 Dec 2026) | Exact `L^∞ × W^{1,∞}` test pairs with positive essential infimum (`∃ c > 0, ∀ᵐ x, c ≤ μ x`) |
| `IsWeakSolution.variational` (`Integrable` conjunct + `0 ≤ ∫ ...`) | ruled (docs/SPEC_CHANGES.md, 11 Nov 2026 & 26 Dec 2026) | Explicit integrability of the variational integrand eliminates the non-integrable fallback `∫ = 0` |

## Separate verdicts for the definitions

1. **Body:** Both predicates faithfully transcribe `def:strong` and `def:weak`, including the `L^1 × W^{1,1}` spaces, `WithTop ℝ` Hamilton–Jacobi condition, `flux` at `m = 0`, positive essential infimum on test densities, and explicit integrability of the variational integrand.
2. **Carrier / type:** Both are `Prop`-valued structures.
3. **Well-definedness independent of representatives:** Every condition holds `∀ᵐ x ∂cubeMeasure d` or via `Integrable`/`MemLp`/Bochner integrals with respect to `cubeMeasure d`, so modifying `m, u, Du, μ, υ, Dυ, V, H, DpH` on a null set of `UnitCube d` or outside `UnitCube d` preserves both predicates.
4. **Characterization vs consistency:** On data satisfying `(H1)–(H3)` (for strong solutions) or `onH.monotone` (for weak solutions) and measurable `V`, the predicates characterize `def:strong` and `def:weak` verbatim.
5. **Arbitrary choices / junk values:** In `IsStrongSolution`, `extendedH` and `flux` agree with the unique limits given by `(H2)` and `(H3)` whenever those hold on the data; `m ≥ 0` a.e. excludes the `m < 0` branch; `m` and `flux` are integrable and `φ, φ.gradient` are bounded, so the transport integral is never junk. In `IsWeakSolution`, explicit `Integrable` of the integrand prevents any non-integrable `0` fallback, and `c ≤ μ x` a.e. keeps `μ > 0` a.e. so `H` and `DpH` are evaluated only in their domain `m > 0`.

## Checks

- **Vacuity:** Non-vacuous (e.g., `H(x,p,m) = euclNorm p ^ 2 - m`, `V = 0`, `m = 1`, `u = 1`, `Du = 0`).
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `FGU-Exact-Solutions`.
