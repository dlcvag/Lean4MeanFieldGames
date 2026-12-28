Verdict: PASS

# Fidelity Audit: `Lp-Differentiability-Sobolev`

- **Note:** `vault/AnalysisBase/Sobolev/Lp-Differentiability-Sobolev.md`
- **Lean declarations:** `AnalysisBase.Sobolev.ae_tendsto_lpstar_of_locally_w1p`, `AnalysisBase.Sobolev.ae_tendsto_lpstar_w1p`
- **Challenge:** `Challenges/AnalysisBase/Sobolev/LpDifferentiability.lean`
- **Specs:** `lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean`, `lean/AnalysisBase/Interface/Sobolev/Boundary.lean`
- **Source:** `evansgariepy2015` — L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §6.1.2, Theorem 6.2, printed pp. 260–262.

## Premises first (from the source)

Before comparing the note or the Lean declarations, Theorem 6.2 (p. 260) states:

- Assume $f \in W^{1, p}_{\mathrm{loc}}(\mathbb{R}^n)$ for some $1 \le p < n$ (which forces $n \ge 2$), with weak derivative $Df$ and Sobolev conjugate $p^* = \frac{np}{n - p}$.
- **Claim:** For $\mathcal{L}^n$-a.e. $x \in \mathbb{R}^n$,
  $$\left(\fint_{B(x, r)} \lvert f(y) - f(x) - Df(x) \cdot (y - x) \rvert^{p^*}\,dy\right)^{1/p^*} = o(r) \qquad \text{as } r \to 0^+.$$
- (In Step 3 of the proof, p. 261, the book cites "Theorem 4.9, (ii)" — recorded as misprint 5 in `paper_registry/misprints/EvansGariepy2015.md`.)

## Binder and hypothesis table

Covers both (1) `ae_tendsto_lpstar_w1p` (open-set version) and (2) `ae_tendsto_lpstar_of_locally_w1p` (local $\mathbb{R}^{n+1}$ version).

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{n : ℕ}` | source | Writes the ambient dimension as $N = n + 1$ (both theorems). |
| `{p : ℝ}` | source | Integrability exponent $p$ (both). |
| `(hp : 1 ≤ p)` | source | Lower bound $1 \le p$ of Theorem 6.2 (both). |
| `(hpn : p < (n : ℝ) + 1)` | source | Strict upper bound $p < N = n + 1$ of Theorem 6.2, forcing $N \ge 2$ and positive denominators (both). |
| `[Fact (1 ≤ ENNReal.ofReal p)]` | typing | Typeclass witness required to form `W1p volume _ (ENNReal.ofReal p)` (both). |
| `{Ω : Opens (Ambient (n + 1))}` | ruled (plan.md, section 14) | Open-set generalization of $\mathbb{R}^N$ in (1) `ae_tendsto_lpstar_w1p`. Proof sketch: at a.e. $x \in \Omega$, $x$ is an $L^1$-Lebesgue point of $u$ and an $L^p$-Lebesgue point of $\nabla u$, and $B(x, r) \subset \Omega$ for sufficiently small $r > 0$. Applying `ball_sobolev_poincare` to $g(y) = u(y) - u(x) - \langle \nabla u(x), y - x \rangle$ on $B(x, \rho)$ and dyadic telescoping on $A(\rho) = \fint_{B(x, \rho)} g$ (with $A(\rho) \to 0$) yields $r^{-1} (\fint_{B(x, r)} \lvert g \rvert^{p^*})^{1/p^*} \to 0$ as $r \to 0^+$. |
| `(u : W1p volume Ω (ENNReal.ofReal p))` | source | Sobolev function $u \in W^{1, p}(\Omega)$ in (1). |
| `{f : Ambient (n + 1) → ℝ}` | source | Function $f : \mathbb{R}^{n+1} \to \mathbb{R}$ in (2). |
| `{g : Ambient (n + 1) → Ambient (n + 1)}` | source | Weak gradient representative $g : \mathbb{R}^{n+1} \to \mathbb{R}^{n+1}$ in (2). |
| `(hloc : ∀ x, ∃ U : Opens (Ambient (n + 1)), x ∈ U ∧ ∃ w : W1p volume U (ENNReal.ofReal p), ⇑(TauCeti.W1p.value w) =ᵐ[volume.restrict U] f ∧ ⇑(TauCeti.W1p.gradient w) =ᵐ[volume.restrict U] g)` | source | Pointwise local form of $f \in W^{1, p}_{\mathrm{loc}}(\mathbb{R}^{n+1})$ with weak gradient $g$ in (2), equivalent to the standard compact-subset definition (via balls around each point and partitions of unity). |

## Detailed comparison

1. **Both statements:**
   - `ae_tendsto_lpstar_w1p` gives the conclusion for `volume.restrict Ω`-a.e. $x$, using `TauCeti.W1p.value u` and `TauCeti.W1p.gradient u`.
   - `ae_tendsto_lpstar_of_locally_w1p` gives the conclusion for `volume`-a.e. $x$ on $\mathbb{R}^{n+1}$, using the supplied representatives `f` and `g`.
   - The inner product `⟪g x, y - x⟫_ℝ` matches $Df(x) \cdot (y - x)$ under the Riesz identification of `TauCeti.W1p.gradient`.
2. **Exponents, finiteness, and junk values:**
   - `1 ≤ p < (n : ℝ) + 1` ensures $N = n + 1 \ge 2$ and positive denominators in both $p^* = \frac{(n+1)p}{(n+1)-p}$ and $1/p^* = \frac{(n+1)-p}{(n+1)p}$.
   - Using the lower Lebesgue average `⨍⁻` in `ℝ≥0∞` with `Tendsto ... (𝓝[>] 0) (𝓝 0)` asserts both finiteness of the $L^{p^*}$-average for all sufficiently small $r > 0$ and convergence to $0$, avoiding Bochner non-integrability `0` junk values.
   - `r > 0` in `𝓝[>] 0` avoids `r = 0` division in `r⁻¹`.
   - No `fderiv` or arbitrary choice appears.
3. **Constants and witnesses:** None in either conclusion.
4. **Vacuity and fidelity:** Non-vacuous (e.g., `n = 1`, `p = 1`, `f = 0`, `g = 0`). The vault note's `## Fidelity` section accurately documents the `N = n + 1` indexing, pointwise local $W^{1,p}_{\mathrm{loc}}$, `lintegral` form, departure in step 2 (dyadic telescoping via `Ball-Sobolev-Poincare`), and misprint 5 of `paper_registry/misprints/EvansGariepy2015.md`.
