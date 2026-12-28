# Fidelity comparison: Torus-Quadratic-MFG-Uniqueness

Auditor: codex (OpenAI). Independent statement audit, 2026-11-29.

## Source premises recorded before reading the note and Lean

Source inspected first: GPV local PDF, Chapter 1, pp. 9 and 13, (1.3), Theorem 1.3 and identity (1.24). The printed theorem is time-dependent classical uniqueness with prescribed initial density and terminal value, under strict Lasry–Lions monotonicity of the coupling. Pairing the difference equations gives a nonnegative coupling term and (m₁+m₂)|Du₁-Du₂|²/2. The stationary analogue has an unknown ergodic constant and an additive-constant ambiguity in u. For strictly positive classical densities, strictly increasing local g, and normalized mean-zero u, the same identity should give m₁=m₂, then Du₁=Du₂, u₁=u₂ and H̄₁=H̄₂. This is a derived stationary lemma, not the time-dependent theorem as printed. The same ν,V,g must be used for both solutions.

## Binder audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | ruled | plan.md section 14: concrete torus setting; d=0 checked below. |
| ν | source | Stationary diffusion coefficient, GPV (6.1). |
| hν | standing | GPV p. 61 explicitly allows ε≥0. |
| P | ruled | plan.md section 14: concrete drift parameter as in GPV (2.4); cancellation checked below. |
| V | source | Fixed common spatial potential. |
| F | source | Common possibly nonlocal coupling; GPV pp. 13 and 61. |
| u₁ | source | The two stationary solution triples of (6.1). |
| u₂ | source | The two stationary solution triples of (6.1). |
| m₁ | source | The two stationary solution triples of (6.1). |
| m₂ | source | The two stationary solution triples of (6.1). |
| Hbar₁ | source | The two stationary solution triples of (6.1). |
| Hbar₂ | source | The two stationary solution triples of (6.1). |
| hu₁ | standing | GPV p. 61 defines classical solutions using C∞ functions. |
| hu₂ | standing | GPV p. 61 defines classical solutions using C∞ functions. |
| hm₁ | standing | GPV p. 61 defines classical solutions using C∞ functions. |
| hm₂ | standing | GPV p. 61 defines classical solutions using C∞ functions. |
| hu₁_per | standing | Periodic setting of (6.1). |
| hu₂_per | standing | Periodic setting of (6.1). |
| hm₁_per | standing | Periodic setting of (6.1). |
| hm₂_per | standing | Periodic setting of (6.1). |
| hm₁_pos | standing | GPV p. 61 explicitly assumes strictly positive classical densities. |
| hm₂_pos | standing | GPV p. 61 explicitly assumes strictly positive classical densities. |
| hm₁_mass | source | Unit mass in (6.1). |
| hm₂_mass | source | Unit mass in (6.1). |
| hu₁_zero | standing | Fixes stationary additive constant, as in GPV (2.2). |
| hu₂_zero | standing | Fixes stationary additive constant, as in GPV (2.2). |
| hhjb₁ | source | The corresponding stationary equation at every x. |
| hhjb₂ | source | The corresponding stationary equation at every x. |
| hfp₁ | source | The corresponding stationary equation at every x. |
| hfp₂ | source | The corresponding stationary equation at every x. |
| hmon | source | Strict Lasry–Lions inequality (1.22), needed only for the two given densities. |
| m₁≠m₂ in hmon | source | Strict monotonicity applies to distinct densities. |
| x in each pointwise hypothesis | source | Every spatial point, not merely a.e. |
| k in each IsPeriodic | standing | Every integer translation. |
| x in each IsPeriodic | standing | Every translated point. |
| x in cell integrals | typing | Integration variable. |
| y in differentiated fluxes | typing | Flux evaluation variable. |

## Comparison and checks

Verdict: PASS

The note is explicitly stationary, periodic, quadratic, smooth and strictly positive; its Fidelity section distinguishes that setting from GPV's time-dependent Theorem 1.3. The stationary equations and classical conventions are actually printed in GPV (6.1), p. 61, which was also inspected visually. Plan.md section 14 expressly identifies stationary torus uniqueness as a downstream target. The source's identity (1.24) supplies the method, not a verbatim stationary theorem. The note's assertion that Theorem 1.3 itself treats “general strictly convex Hamiltonians” is overbroad: the inspected display is quadratic. This bibliographic overstatement does not hide a restriction of the audited quadratic statement and should be corrected. The present result does not count as full time-dependent/general-Hamiltonian uniqueness.

The implementation and challenge signatures agree. In particular hmon is only an implication for the two supplied densities, not a global hypothesis over every function Rᵈ→R. That is sufficient and matches the displayed pairwise condition in the note. Abstract F is evaluated only at the solutions; no assertion of representative-independent action on arbitrary functions is needed because these are smooth pointwise functions.

Independent proof: multiply the difference HJ equation by m₁-m₂, test each FP equation with w=u₁-u₂, and integrate on the cell. Equal masses cancel the ergodic constants; periodic integration by parts cancels the diffusion terms. The quadratic identity cancels P as well, leaving ∫(F[m₁]-F[m₂])(m₁-m₂)=-½∫(m₁+m₂)‖∇w‖²≤0. Strict monotonicity forces equal densities. The continuous nonnegative energy integrand then vanishes pointwise, since every open cell neighborhood has positive measure and periodicity covers Rᵈ. Positive m gives ∇w=0, connectedness gives constant w, and zero means give w=0. The HJ equations now give equal Hbar. This proves the full stated triple uniqueness, including ν=0; it does not claim it for vacuum densities or without fixing constants.

`IsPeriodic f` unfolds to ∀k:Fin d→Z, ∀x, f(x+k)=f(x); `euclideanCell d` is exactly (0,1]^d. These are definitions, not bundles with hidden regularity. Their bodies, carriers and interpretation pass; the lattice k and evaluation point x are universally quantified. The Euclidean gradient is Mathlib's gradient; trace of its derivative is the classical Laplacian and trace of the vector-field derivative is divergence, under the displayed smoothness. No arbitrary quotient representative or `Classical.choose` affects these pointwise statements. Cell faces have measure zero and cell volume is one, including the zero-dimensional singleton.

Even if V and each F[mᵢ] are separately rough, subtracting the two HJ equations expresses their difference as a smooth periodic function plus a constant. Thus the monotonicity integrand is genuinely integrable. There are no integrals of V or of F[mᵢ] alone. All differentiated functions are smooth. Nonvacuous example: P=V=0, F[m]=m, u₁=u₂=0, m₁=m₂=1, Hbar₁=Hbar₂=-1, any ν≥0. At d=0 the mass and mean constraints give mᵢ=1,uᵢ=0 and the HJ equations determine the constant. There are no existential output witnesses, hidden quantitative constants, or choices. The four named known traps do not occur.

## Mechanical evidence and limits

`python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concern FGU/GPSM paper notes, not this statement. It reported no zero-argument Prop warning for this statement. The aggregate 388 undocumented upstream declarations is not a statement-specific warning. I inspected the local definitions used below; a clean coherence result is not a mathematical proof. No build, audit-recording command, approval, or writing git command was run. No other comparison was read.

Implementation: `lean/MFG/LinearQuadratic/TorusQuadratic.lean`. Challenge: `Challenges/MFG/LinearQuadratic/TorusQuadratic.lean`; the signatures were compared directly.

## Inspected Lean signature

```lean
theorem torus_quadratic_mfg_uniqueness {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (P : EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ} {Hbar₁ Hbar₂ : ℝ}
    (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂)
    (hm₁ : ContDiff ℝ ∞ m₁) (hm₂ : ContDiff ℝ ∞ m₂)
    (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁)
    (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂)
    (hm₁_per : AnalysisBase.Domains.IsPeriodic m₁)
    (hm₂_per : AnalysisBase.Domains.IsPeriodic m₂)
    (hm₁_pos : ∀ x, 0 < m₁ x) (hm₂_pos : ∀ x, 0 < m₂ x)
    (hm₁_mass : (∫ x in AnalysisBase.Domains.euclideanCell d, m₁ x) = 1)
    (hm₂_mass : (∫ x in AnalysisBase.Domains.euclideanCell d, m₂ x) = 1)
    (hu₁_zero : (∫ x in AnalysisBase.Domains.euclideanCell d, u₁ x) = 0)
    (hu₂_zero : (∫ x in AnalysisBase.Domains.euclideanCell d, u₂ x) = 0)
    (hhjb₁ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u₁) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient u₁ x‖ ^ 2 + V x = F m₁ x + Hbar₁)
    (hhjb₂ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u₂) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient u₂ x‖ ^ 2 + V x = F m₂ x + Hbar₂)
    (hfp₁ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m₁) x).toLinearMap -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y => m₁ y • (P + gradient u₁ y)) x).toLinearMap = 0)
    (hfp₂ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m₂) x).toLinearMap -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y => m₂ y • (P + gradient u₂ y)) x).toLinearMap = 0)
    (hmon : m₁ ≠ m₂ →
      0 < ∫ x in AnalysisBase.Domains.euclideanCell d, (F m₁ x - F m₂ x) * (m₁ x - m₂ x)) :
    m₁ = m₂ ∧ u₁ = u₂ ∧ Hbar₁ = Hbar₂
```
