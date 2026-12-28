# Claude audit: Cylinder-Spatial-Poincare-Wirtinger

Auditor: claude (anthropic), 15 December 2026. Fingerprint ce58dc7ea214044f27272210b613aeef74274c09a6b07e3f056471ce16cd56c8.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the sources first, as if
the statement were new. Any earlier Claude comparison of this note was not read; this one replaces it.

## Premises first (from the sources)

Evans (2010), §5.8.1, Theorem 1 (Poincaré's inequality), printed p. 290: $U \subset \mathbb R^n$
bounded, connected, open, $C^1$ boundary; $1 \le p \le \infty$; there is $C = C(n,p,U)$ with
$\|u - (u)_U\|_{L^p(U)} \le C\|Du\|_{L^p(U)}$ for each $u \in W^{1,p}(U)$, $(u)_U$ the average over $U$.

Brezis (2011), Comments on Chapter 9, 3(A), printed pp. 312–313: $\Omega$ connected, open, of class
$C^1$, $1 \le p \le \infty$; $\|u - \bar u\|_p \le C\|\nabla u\|_p$ for all $u \in W^{1,p}(\Omega)$,
$\bar u$ the mean over $\Omega$. Stated without proof.

Quantifiers: fixed domain and exponent, one constant for every $u$; unspecified constant; full gradient.

## Source against note

The note applies the Poincaré–Wirtinger inequality on each spatial slice $\{t\} \times \mathbb T^d$ of the
cylinder (a compact connected manifold without boundary, the periodic setting of plan.md section 14)
and integrates in time. Its Fidelity section says plainly that neither source prints this cylinder
estimate or the constant $d$, that a separate mean is subtracted on each slice, that only spatial weak
derivatives are assumed, and that $p = \infty$ here is the project's. Nothing of the source is
restricted: every $f$ with spatial weak derivatives, every $1 \le p \le \infty$. The time direction
carries no derivative, which is why slice means and not the cylinder mean are subtracted.

**Proof sketch (my own) that the general statement is true.**

1. Torus estimate with constant one per direction. For $h \in C^1$ periodic and $x, y$ in the unit
   cell, join $x$ to $y$ changing one coordinate at a time:
   $|h(x) - h(y)| \le \sum_i \int_0^1 |\partial_i h(z_i(x,y,s))|\,ds$, where $z_i$ has coordinates
   $y_1, \dots, y_{i-1}, x_i + s, x_{i+1}, \dots, x_d$ (the $i$th step runs forward along the coordinate
   circle from $x_i$ to $y_i$, and is bounded by the integral over the whole circle).
   Then $|h(x) - \int h| \le \int|h(x) - h(y)|dy$, and Minkowski in $x$ plus the fact that
   $(x, y, s) \mapsto z_i$ pushes the product Haar measure to Haar measure give
   $\|h - \int h\|_{L^p(\mathbb T^d)} \le \sum_i\|\partial_i h\|_{L^p(\mathbb T^d)}$ for every $1 \le p \le \infty$;
   by density of smooth periodic functions in $W^{1,p}(\mathbb T^d)$ for $p < \infty$, and through the
   Lipschitz representative (or the limit $p \to \infty$, the constant being uniform in $p$ on a
   probability space) for $p = \infty$, this holds on $W^{1,p}(\mathbb T^d)$.
2. Slices. Testing the cylinder identity with $\varphi(t,x) = \psi(t)\chi(x)$, $\psi \in C^1(\mathbb R)$ with
   compact support, $\chi$ a smooth periodic function, gives $\int g_i(t,\cdot)\chi + \int f(t,\cdot)\partial_i\chi
   = 0$ for a.e. $t \in (0,T)$; a countable dense family of $\chi$ makes the null set independent of
   $\chi$. By Fubini, $f(t,\cdot), g_i(t,\cdot) \in L^p(\mathbb T^d)$ for a.e. $t$.
3. Apply 1 on each slice, raise to the $p$th power, integrate in $t$ and use Minkowski in $\ell^1$:
   $\|f - m\|_{L^p(\mu_{d,T})} \le \sum_i\|g_i\|_{L^p(\mu_{d,T})}$ ($p < \infty$), and essential suprema
   for $p = \infty$. Since $d \ge 1$ whenever the sum is nonempty, $\sum_i \le d\sum_i$. For $d = 0$ the
   torus is a point and $f - m = 0$. For $T \le 0$ the measure is zero.

So the statement is true with constant $d$ (even with $1$).

## Note against Lean

Lean `AnalysisBase.Sobolev.cylinder_spatial_poincare_wirtinger`, challenge
`Challenges.AnalysisBase.Sobolev.CylinderPoincare`
(`Challenges/AnalysisBase/Sobolev/CylinderPoincare.lean`), importing `AnalysisBase.Spec.Sobolev.Cylinder`.
`HasWeakSpaceDeriv i f g` is: `Integrable f`, `Integrable g` on `cylinderMeasure d T`, and for every
`C1PeriodicTest` $\varphi$ (globally $C^1$ on $\mathbb R \times \mathbb R^d$, periodic in space, no time-face
condition), $\int g\varphi = -\int f\,\partial_i\varphi$ with `fderiv` in the direction $(0, e_i)$.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | source | space dimension; $d = 0$ allowed |
| `T : ℝ` | ruled (plan.md section 14, Sobolev spaces on space-time cylinders) | time horizon; $T \le 0$ gives the zero measure and a trivial statement |
| `p : ℝ≥0∞` | source | the exponent |
| `hp : 1 ≤ p` | source | $1 \le p \le \infty$ in both sources |
| `f : ℝ × UnitAddTorus (Fin d) → ℝ` | source | the function $u$ |
| `g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ` | source | its spatial partial derivatives |
| `hf : MemLp f p (cylinderMeasure d T)` | source | $u \in L^p$ |
| `hg : ∀ i, MemLp (g i) p (cylinderMeasure d T)` | source | $\partial_i u \in L^p$ |
| `hweak` field: `Integrable f` | typing | implied by `hf` on a finite measure, $p \ge 1$; needed so the pairing is a true integral |
| `hweak` field: `Integrable (g i)` | typing | implied by `hg` likewise |
| `hweak` field: identity against every `C1PeriodicTest` | ruled (plan.md section 14, Sobolev spaces on space-time cylinders) | the periodic spatial weak derivative on the cylinder; periodic tests replace $C^1_c(U)$ tests |

**Note against Lean, in detail.** The left side is the `eLpNorm` on `cylinderMeasure d T` of
$z \mapsto f(z) - \int f(z_1, y)\,d\mu_d(y)$, i.e. $f(t,x) - m(t)$. The Bochner slice integral is $0$ on
the $t$-null set where the slice is not integrable; this null set does not change the norm, and the
note says so. The right side is `(d : ℝ≥0∞) * ∑ i, eLpNorm (g i) p _`, the displayed bound.
Quantifiers, endpoints and degenerate cases ($d = 0$, $T \le 0$) agree with the Statement.

**Constants and witnesses.** Explicit $d$, independent of $p$, $T$ and $f$; the sources' constant
depends on the domain and $p$. The sketch shows $d$ (indeed $1$) suffices.

## Vacuity, junk values, definitions

- Vacuity: satisfiable ($f = 0$, $g = 0$; or $f(t,x) = \sin(2\pi x_1)$ with $g_1 = 2\pi\cos(2\pi x_1)$).
- Junk values: the slice integral is discussed above (null set of $t$ only); test derivatives are
  `fderiv` of $C^1$ functions, hence genuine; the pairings are of integrable functions against bounded
  ones, so true integrals.
- Definitions: `cylinderMeasure`, `torusMeasure`, `C1PeriodicTest`, `HasWeakSpaceDeriv` mean what their
  docstrings and notes ([[Cylinder-Measure]], [[Cylinder-Weak-Derivatives]]) say.
- Readability: standard.
- Weak target: no.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
