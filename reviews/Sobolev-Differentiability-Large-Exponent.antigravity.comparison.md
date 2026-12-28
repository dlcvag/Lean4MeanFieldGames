Verdict: PASS

# Fidelity Audit: `Sobolev-Differentiability-Large-Exponent`

- **Note:** `vault/AnalysisBase/Sobolev/Sobolev-Differentiability-Large-Exponent.md`
- **Lean declarations:** `AnalysisBase.Sobolev.exists_continuous_ae_eq_hasFDerivAt_of_locally_w1p`, `AnalysisBase.Sobolev.w1p_ae_hasFDerivAt_preciseRepresentative`
- **Challenge:** `Challenges/AnalysisBase/Sobolev/DifferentiabilitySobolev.lean`
- **Spec:** `lean/AnalysisBase/Interface/Sobolev/Boundary.lean`
- **Source:** `evansgariepy2015` — L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §6.2, Definition 6.2 and Theorem 6.5, printed pp. 265–266.

## Premises first (from the source)

Before comparing the note or the Lean declarations, Theorem 6.5 (p. 265) states:

- Assume $f \in W^{1, p}_{\mathrm{loc}}(\mathbb{R}^n)$ for some $n < p \le \infty$.
- **Claim:** $f$ is differentiable $\mathcal{L}^n$-a.e., and its derivative equals its weak derivative $\mathcal{L}^n$-a.e.
- (Definition 6.2 on p. 265 prints `L(x - y)` in place of `L(y - x)` — recorded as misprint 6 in `paper_registry/misprints/EvansGariepy2015.md`. Moreover, the theorem holds for the continuous representative of $f$, since modifying $f$ on a countable dense null set destroys differentiability everywhere.)

## Binder and hypothesis table

Covers both (1) `w1p_ae_hasFDerivAt_preciseRepresentative` (open-set version) and (2) `exists_continuous_ae_eq_hasFDerivAt_of_locally_w1p` (local $\mathbb{R}^n$ version).

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{n : ℕ}` | ruled (plan.md, section 14) | Ambient dimension $n \ge 0$ (both theorems; allowing $n = 0$ mildly generalizes $n \ge 1$). Proof sketch for $n = 0$: `EuclideanSpace ℝ (Fin 0)` is a singleton, so any function is constant and continuous, and has Fréchet derivative `0 = innerSL ℝ (g x)` everywhere. |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p \in [1, \infty]$, covering both finite $n < p < \infty$ and $p = \infty$ (both). |
| `[Fact (1 ≤ p)]` | standing | Sobolev spaces $W^{1, p}$ are defined for $1 \le p \le \infty$ (also forced by $n < p$ when $n \ge 1$; both). |
| `{Ω : Opens (EuclideanSpace ℝ (Fin n))}` | ruled (plan.md, section 14) | Open-set generalization of $\mathbb{R}^n$ in (1) `w1p_ae_hasFDerivAt_preciseRepresentative`. Proof sketch: choose a finite exponent $q$ with $n < q \le p$ (for $p = \infty$, take e.g. $q = n + 1$); on any ball inside $\Omega$, $u \in W^{1, q}$. For a.e. $x \in \Omega$, $x$ is an $L^q$-Lebesgue point of $\nabla u$ and $B(x, 2\|y - x\|) \subset \Omega$ for sufficiently small $\|y - x\|$. Applying the local Morrey estimate to the precise representative of $v(y) = u(y) - u^*(x) - \langle y - x, \nabla u(x) \rangle$ yields $\lvert v(y) \rvert \le C \|y - x\| (\fint_{B(x, 2\|y - x\|)} \|\nabla u - \nabla u(x)\|^q)^{1/q} = o(\|y - x\|)$, giving `HasFDerivAt u* (innerSL ℝ (∇u x)) x`. |
| `(hp : (n : ℝ≥0∞) < p)` | source | Supercritical exponent condition $n < p \le \infty$ of Theorem 6.5 (both). |
| `(u : W1p volume Ω p)` | source | Sobolev function $u \in W^{1, p}(\Omega)$ in (1). |
| `{f : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Function $f : \mathbb{R}^n \to \mathbb{R}$ in (2). |
| `{g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}` | source | Weak gradient representative $g : \mathbb{R}^n \to \mathbb{R}^n$ in (2). |
| `(hloc : ∀ x, ∃ U : Opens (EuclideanSpace ℝ (Fin n)), x ∈ U ∧ ∃ w : W1p volume U p, ⇑(TauCeti.W1p.value w) =ᵐ[volume.restrict U] f ∧ ⇑(TauCeti.W1p.gradient w) =ᵐ[volume.restrict U] g)` | source | Pointwise local form of $f \in W^{1, p}_{\mathrm{loc}}(\mathbb{R}^n)$ with weak gradient $g$ in (2), equivalent to the compact-subset definition. |

## Detailed comparison

1. **Continuous representative and `HasFDerivAt`:**
   - In (2), `∃ f', Continuous f' ∧ f' =ᵐ[volume] f ∧ ∀ᵐ x, HasFDerivAt f' (innerSL ℝ (g x)) x` states explicitly that $f$ has a continuous version `f'` which is Fréchet differentiable a.e. with derivative `innerSL ℝ (g x)`, correcting the source's tacit identification of $f$ with its continuous version.
   - In (1), `TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u)` supplies the canonical continuous representative on `Ω`.
   - `innerSL ℝ (g x)` is the functional $h \mapsto \langle h, g(x) \rangle$, matching the Riesz identification of `TauCeti.W1p.gradient`.
   - Using `HasFDerivAt` (rather than `fderiv`) establishes genuine Fréchet differentiability and avoids `fderiv`'s junk value `0`.
2. **Edge cases and junk values:**
   - `n = 0` holds trivially (proof sketch above).
   - `p = ⊤` ($p = \infty$) is included, matching the source's $n < p \le \infty$.
   - No Bochner integrals, unguarded divisions, or `fderiv` appear.
3. **Constants and witnesses:** In (2), the witness `f'` is the continuous version of `f` (unique on $\mathbb{R}^n$ since two continuous functions equal a.e. for Lebesgue measure coincide everywhere).
4. **Misprint note:** As recorded in `paper_registry/misprints/EvansGariepy2015.md` (row 6), Definition 6.2 on p. 265 prints $L(x - y)$ in place of $L(y - x)$; Mathlib's `HasFDerivAt` uses the standard $y - x$ convention.
5. **Vacuity and fidelity:** Non-vacuous (e.g., `n = 1`, `p = 2` or `⊤`, `f = 0`, `g = 0`). The vault note's `## Fidelity` section accurately documents the explicit continuous representative, pointwise local $W^{1,p}_{\mathrm{loc}}$, `innerSL`, `HasFDerivAt`, `n = 0`, and `p = ∞`.
