# Claude audit: Cylinder-Poincare-Wirtinger

Auditor: claude (anthropic), 15 December 2026. Fingerprint ce96818f39e0f4a09448d9673ec605a3c7e349a21e09068809bb7e5722f99268.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the sources first, as if
the statement were new. Any earlier Claude comparison of this note was not read; this one replaces it.

## Premises first (from the sources)

Evans (2010), §5.8.1, Theorem 1 (Poincaré's inequality), printed p. 290: $U \subset \mathbb R^n$
bounded, connected, open, with $C^1$ boundary; $1 \le p \le \infty$. There is $C = C(n, p, U)$ with
$\|u - (u)_U\|_{L^p(U)} \le C\|Du\|_{L^p(U)}$ for each $u \in W^{1,p}(U)$, where $(u)_U$ is the average of
$u$ over $U$. Proof by contradiction and compactness, so the constant is not explicit.

Brezis (2011), Comments on Chapter 9, 3(A), printed pp. 312–313 (Poincaré–Wirtinger): $\Omega$ connected,
open, of class $C^1$ (bounded in the context), $1 \le p \le \infty$; there is $C$ with
$\|u - \bar u\|_p \le C\|\nabla u\|_p$ for all $u \in W^{1,p}(\Omega)$, $\bar u = |\Omega|^{-1}\int_\Omega u$.
Stated without proof.

Quantifiers in both: for a fixed domain and exponent, one constant for all $u$; the mean is the
normalized integral over the domain; no boundary condition.

## Source against note

The setting changes from a bounded connected $C^1$ domain of $\mathbb R^n$ to the space-time cylinder
$(0,T) \times \mathbb T^d$ (periodic in space, an interval in time), which is a connected domain with
no boundary in the spatial directions. plan.md section 14 makes periodic and cylinder settings the
default for Sobolev spaces, and the Fidelity section says plainly that neither source states the
displayed periodic-cylinder formula or its explicit constants, that the constant $d+1$ is nonoptimal,
and that $p = \infty$ on this cylinder is the project's. Nothing is lost: every $u$ in the cylinder
$W^{1,p}$, every $1 \le p \le \infty$, no boundary condition, and the mean is the normalized mean
($\mu_{d,T}$ has mass $T$). The conclusion is stronger in form (explicit constants, time and space
derivatives separated).

**Proof sketch (my own) that the general statement is true.** Let $f, g_t, g_i$ be the components.

1. Spatial part: by [[Cylinder-Spatial-Poincare-Wirtinger]] (sketched in my audit of that note),
   $\|f - m\|_p \le \sum_i\|g_i\|_p$ with $m(t) = \int_{\mathbb T^d} f(t,\cdot)\,d\mu_d$; the constant
   there is even $1$, so $d$ is safe for $d \ge 1$, and for $d = 0$ both sides vanish.
2. Temporal part: test the weak time identity with $\varphi(t,x) = \psi(t)$, $\psi \in C^1_c((0,T))$
   (constant in space, hence periodic, and vanishing on both time faces). Fubini gives
   $\int_0^T m\psi' = -\int_0^T G\psi$ with $G(t) = \int g_t(t,\cdot)\,d\mu_d \in L^1(0,T)$, so $m$ has an
   absolutely continuous representative with $|m(t) - m(s)| \le \int_0^T|G| \le \|g_t\|_{L^1(\mu_{d,T})}$.
   The cylinder mean is $\bar f = T^{-1}\int_0^T m$, so $|m(t) - \bar f| \le \|g_t\|_{L^1}$ for a.e. $t$,
   and $\|m - \bar f\|_{L^p(\mu_{d,T})} \le T^{1/p}\|g_t\|_{L^1} \le T^{1/p}T^{1-1/p}\|g_t\|_{L^p} = T\|g_t\|_p$
   (Hölder on a measure of mass $T$; for $p = \infty$ read $T^{1/p} = 1$).
3. Triangle inequality: $\|f - \bar f\|_p \le T\|g_t\|_p + \sum_i\|g_i\|_p \le (d+1)(T\|g_t\|_p + \sum_i\|g_i\|_p)$.

So the statement holds for every $d \ge 0$, $T > 0$, $1 \le p \le \infty$.

## Note against Lean

Lean `AnalysisBase.Sobolev.cylinder_poincare_wirtinger`, challenge
`Challenges.AnalysisBase.Sobolev.CylinderPoincare`
(`Challenges/AnalysisBase/Sobolev/CylinderPoincare.lean`), importing `AnalysisBase.Spec.Sobolev.Cylinder`.
The definitions read: `cylinderMeasure d T = (volume.restrict (Ioo 0 T)).prod (torusMeasure d)`, with
`torusMeasure d` the product of normalized Haar measures on the unit circle; `weakGraph d T p` is the
submodule of $(L^p)^{1 + 1 + d}$ cut out, for each component index and each `C1PeriodicTest` (globally
$C^1$, periodic in space; required to vanish at $t = 0$ and $t = T$ only for the time component), by
$\int g\,\varphi + \int f\,\partial\varphi = 0$, through the $L^p$–$L^{p'}$ pairing with the bounded test.
That is exactly the weak derivative identity with the correct sign. `valueMap`, `timeDerivativeMap`,
`spaceDerivativeMap` are the coordinate projections.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | source | space dimension; $d = 0$ allowed |
| `T : ℝ` | ruled (plan.md section 14, Sobolev spaces on space-time cylinders) | time horizon of the cylinder domain; sketch above |
| `hT : 0 < T` | standing | nonempty domain, so the mean (division by the mass $T$) is defined |
| `p : ℝ≥0∞` | source | the exponent |
| `[Fact (1 ≤ p)]` | source | $1 \le p \le \infty$ in both sources |
| `u : SobolevGraph d T p` | ruled (plan.md section 14, Sobolev spaces on space-time cylinders) | $u \in W^{1,p}(U)$ with $U$ the cylinder; sketch above |
| `SobolevGraph` field: value class in $L^p(\mu_{d,T})$ | source | $u \in L^p$ |
| `SobolevGraph` field: time-derivative class in $L^p$ | source | $u_t \in L^p$, a component of $Du$ |
| `SobolevGraph` field: spatial-derivative classes in $L^p$ | source | $u_{x_i} \in L^p$ |
| `SobolevGraph` field: weak time identity against periodic $C^1$ tests vanishing at $t = 0, T$ | ruled (plan.md section 14, Sobolev spaces on space-time cylinders) | the cylinder's interior weak time derivative; periodic tests replace $C^1_c(U)$ tests |
| `SobolevGraph` field: weak spatial identity against periodic $C^1$ tests, no face condition | ruled (plan.md section 14, Sobolev spaces on space-time cylinders) | spatial integration by parts on the torus needs no time-face condition |

**Note against Lean, in detail.** The left side is the `eLpNorm` of
$z \mapsto f(z) - T^{-1}\int f\,d\mu_{d,T}$ with $f$ the value class; this is $\bar f$ of the Statement.
The right side is `((d : ℝ≥0∞) + 1) * (ENNReal.ofReal T * ‖g_t‖_p + ∑ i, ‖g_i‖_p)`, the displayed
estimate. Quantifiers (every $u$), exponent range, $d = 0$ and the absence of any boundary value agree.
Representatives: every quantity is a.e.-invariant, so the choice of `Lp` representative is immaterial.

**Constants and witnesses.** Explicit: $(d+1)$ and $T$, depending only on $d$ and $T$, not on $p$ or
$u$. The sources' constant depends on $n, p, U$; here it is uniform in $p$, which the sketch confirms.

## Vacuity, junk values, definitions

- Vacuity: satisfiable; the zero element of `SobolevGraph`, and constants, and $f(t,x) = t$ with
  $g_t = 1$, $g_i = 0$ (the time test vanishes at both faces, so the identity holds).
- Junk values: the Bochner integral in the mean is of an $L^p$ function on a finite measure, hence of an
  integrable function, so it is the true integral; $T^{-1}$ with $T > 0$. Test derivatives are `fderiv`
  of globally $C^1$ functions, hence genuine.
- Definitions: `cylinderMeasure`, `C1PeriodicTest`, `weakGraph`, `SobolevGraph` and the three maps mean
  what their docstrings and the notes [[Cylinder-Measure]], [[Cylinder-Weak-Derivatives]],
  [[Cylinder-Sobolev-Space]] say.
- Readability: every hypothesis is standard ("$u \in W^{1,p}$ of the cylinder").
- Weak target: no; it is the full mean-subtraction inequality on this domain.
- Known traps: none apply (no `HasCompactSupport`, no duality claim, real-valued).

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
