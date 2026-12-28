# Report: `WAVE-SPHERICAL-MEANS`

## 1. Summary of what was stated and proved

All three requested modules from L. C. Evans, *Partial Differential Equations*, 2nd ed., Section
2.4.1 (printed pp. 70–77, PDF pp. 86–93) were stated and proved completely without `sorry`, custom
axioms, or metaprogramming, with exact matching signatures recorded in
`docs/proposals/WAVE-SPHERICAL-MEANS.md`:

1. **`lean/PDEBase/Hyperbolic/RadialIdentities.lean`** (`PDEBase.Hyperbolic`, Evans §2.4.1, Lemma 2,
   printed p. 74):
   - `radialInvDeriv`: the one-variable radial operator
     $(\mathrm{radialInvDeriv}\,\phi)(r) = (1 / r)\,\phi'(r)$.
   - `radialCoeff`: the real constants $\beta_j^k$ ($k \ge 1$, $0 \le j \le k - 1$), defined by the
     recurrence from Step 2 of Evans's proof (printed p. 75), making independence of $\phi$
     structural.
   - `radialInvDeriv_iterate_contDiffOn`: if $\phi$ is $C^n$ on $\{0\}^c$ and $m \le n$, then
     `radialInvDeriv^[m] φ` is $C^{n - m}$ on $\{0\}^c$, certifying that every intermediate
     derivative in Lemma 2 is non-vacuous.
   - `iteratedDeriv_two_radialInvDeriv_iterate` (Lemma 2 (i)): for $k \ge 1$,
     $\phi \in C^{k + 1}(\mathbb{R})$, and $r \neq 0$,
     `iteratedDeriv 2 (radialInvDeriv^[k - 1] (fun s => s ^ (2 * k - 1) * φ s)) r = radialInvDeriv^[k] (fun s => s ^ (2 * k) * deriv φ s) r`.
   - `radialInvDeriv_iterate_pow_mul` (Lemma 2 (ii)): for $k \ge 1$,
     $\phi \in C^{k + 1}(\mathbb{R})$, and $r \neq 0$,
     `radialInvDeriv^[k - 1] (fun s => s ^ (2 * k - 1) * φ s) r = ∑ j ∈ Finset.range k, radialCoeff k j * r ^ (j + 1) * iteratedDeriv j φ r`.
   - `radialCoeff_zero` (Lemma 2 (iii)): for $k \ge 1$,
     `radialCoeff k 0 = ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)` and
     `radialCoeff k 0 = ((2 * k - 1).doubleFactorial : ℝ)`.

2. **`lean/PDEBase/Hyperbolic/SphericalMeans.lean`** (`PDEBase.Hyperbolic`, Evans §2.4.1, Lemma 1
   for $n = 3$, printed p. 70):
   - `sphericalMean`: unit-sphere average `⨍ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f (x + r • z) ∂volume.toSphere`
     using `MeasureTheory.Measure.toSphere`.
   - `sphericalMean_integrable`: integrability on `volume.toSphere` for continuous $f$, certifying
     non-vacuity of `⨍`.
   - `sphericalMean_laplacian`: Darboux's spherical-mean identity
     $\partial_r^2 M_f(x, r) + (2 / r)\,\partial_r M_f(x, r) = M_{\Delta f}(x, r)$ and spatial
     Laplacian commutation $\Delta_x M_f(x, r) = M_{\Delta f}(x, r)$ for $f \in C^2(\mathbb{R}^3)$
     and $r > 0$. Proved directly from orthogonal invariance of `volume.toSphere`
     (`LinearIsometryEquiv.measurePreserving`) by averaging second angular derivatives along
     rotations in the three coordinate planes at angle $0$.
   - `sphericalMean_contDiffOn`: $C^m([0, \infty) \times [0, \infty))$ regularity of
     $(r, t) \mapsto M_{u(\cdot, t)}(x, r)$ for $u \in C^m(\mathbb{R}^3 \times [0, \infty))$.
   - `euler_poisson_darboux` (Lemma 1 for $n = 3$): for $m \ge 2$ and classical wave solutions
     $u \in C^m(\mathbb{R}^3 \times [0, \infty))$ solving $u_{tt} - \Delta u = 0$ on
     $\mathbb{R}^3 \times (0, \infty)$ with $u(\cdot, 0) = g$ and right-hand initial velocity
     $u_t(\cdot, 0^+) = h$, the spherical mean $U(r, t) = M_{u(\cdot, t)}(x, r)$ belongs to
     $C^m([0, \infty) \times [0, \infty))$, solves
     $U_{tt} - U_{rr} - (2 / r) U_r = 0$ on $(0, \infty) \times (0, \infty)$, and satisfies
     $U(r, 0) = M_g(x, r)$ and $U_t(r, 0^+) = M_h(x, r)$ (both `HasDerivWithinAt` and `derivWithin`
     on `Ici 0`) for $r > 0$.

3. **`lean/PDEBase/Hyperbolic/Kirchhoff.lean`** (`PDEBase.Hyperbolic`, Evans §2.4.1c, formula (22),
   printed pp. 72–73, and Theorem 2 specialized to $n = 3$, printed p. 77):
   - `kirchhoff`: Kirchhoff's formula on $\mathbb{R}^3 \times \mathbb{R}$, written via $y = x + t z$
     as `⨍ z : Metric.sphere 0 1, (t * h (x + t • z) + g (x + t • z) + t * fderiv ℝ g (x + t • z) z) ∂volume.toSphere`.
   - `kirchhoff_integrable`: integrability on `volume.toSphere` for $g \in C^1(\mathbb{R}^3)$ and
     continuous $h$, certifying non-vacuity of `fderiv ℝ g` and `⨍`.
   - `kirchhoff_contDiffOn`: $u = \mathrm{kirchhoff}(g, h) \in C^2(\mathbb{R}^3 \times [0, \infty))$
     for $g \in C^3(\mathbb{R}^3)$ and $h \in C^2(\mathbb{R}^3)$.
   - `kirchhoff_wave`: $u_{tt}(x, t) - \Delta u(x, t) = 0$ for all $x \in \mathbb{R}^3$ and $t > 0$.
     Proved by rewriting `kirchhoff g h x t = deriv (fun s => s * sphericalMean g x s) t + t * sphericalMean h x t`,
     showing from `sphericalMean_laplacian` that $w_f(x, t) = t\,M_f(x, t)$ solves the wave equation
     for every $f \in C^2(\mathbb{R}^3)$, and commuting $\partial_t$ with $\Delta_x$ on
     $w_g \in C^3(\mathbb{R}^3 \times \mathbb{R})$ via `ContDiffAt.isSymmSndFDerivAt`.
   - `kirchhoff_tendsto` and `kirchhoff_tendsto_deriv`: $u(x_0, 0) = g(x_0)$,
     `HasDerivWithinAt (fun t => kirchhoff g h x₀ t) (h x₀) (Ici 0) 0`, and the interior limits
     $u(x, t) \to g(x_0)$ and $u_t(x, t) \to h(x_0)$ as $(x, t) \to (x_0, 0)$ with $t > 0$ (using
     antipodal invariance $z \mapsto -z$ of `volume.toSphere` to show $\fint_{S^2} Dg(x_0)(z)\,dS = 0$).

## 2. What Mathlib and the library already had

- **Mathlib (`v4.35.0`)**:
  - `MeasureTheory.Measure.toSphere` (`Mathlib/MeasureTheory/Constructions/HaarToSphere.lean`) and
    `MeasureTheory.average` (`⨍`, `Mathlib/MeasureTheory/Integral/Average.lean`).
  - `InnerProductSpace.instLaplacian` (`Δ`, `Mathlib/Analysis/InnerProductSpace/Laplacian.lean`),
    `laplacian_eq_iteratedFDeriv_orthonormalBasis`, `laplacian_smul`, and `ContDiffAt.laplacian_add`.
  - `LinearIsometryEquiv.measurePreserving` (`Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean`),
    `ContDiffAt.isSymmSndFDerivAt`, `iteratedDeriv`, and `Nat.doubleFactorial`.
  - Mathlib's `Mathlib/Analysis/InnerProductSpace/Harmonic/Basic.lean` proves spherical-average
    constancy for *harmonic* functions (`Δ f = 0`) using the mean value property, not Darboux's
    non-harmonic radial identity $\partial_r^2 M_f + \frac{n - 1}{r}\partial_r M_f = M_{\Delta f}$,
    and has none of Evans's Lemma 2, Euler–Poisson–Darboux, or Kirchhoff's formula.
- **Lean4MFG (`lean/PDEBase/`)**:
  - `PDEBase/Hyperbolic/` had 1D wave modules (`DAlembert.lean`, `WaveHalfLine.lean`,
    `WaveDuhamel.lean`, `WaveEnergy.lean`), whose conventions for space-time regularity on
    `univ ×ˢ Ici 0`, one-sided initial derivatives on `Ici 0`, and interior limits along
    `𝓝[{p | 0 < p.2}] (x₀, 0)` were followed here.
  - `PDEBase/Elliptic/HarmonicMaximum.lean` established the convention of using Mathlib's `Δ`
    (`open Laplacian`) on `EuclideanSpace ℝ (Fin n)`.

## 3. What was left out

Nothing was left out. Every result in `TASK.md` (Lemma 2 parts (i)–(iii), Lemma 1 in dimension 3,
and Kirchhoff's formula in dimension 3 with $C^2$ regularity, wave equation, and initial conditions)
was stated and proved.

## 4. New public definitions requiring owner approval

None of these are placed under `Spec/`; all four live in `lean/PDEBase/Hyperbolic/` and require the
owner's approval before challenges and vault notes are created:

1. `PDEBase.Hyperbolic.radialInvDeriv` (`lean/PDEBase/Hyperbolic/RadialIdentities.lean`)
2. `PDEBase.Hyperbolic.radialCoeff` (`lean/PDEBase/Hyperbolic/RadialIdentities.lean`)
3. `PDEBase.Hyperbolic.sphericalMean` (`lean/PDEBase/Hyperbolic/SphericalMeans.lean`)
4. `PDEBase.Hyperbolic.kirchhoff` (`lean/PDEBase/Hyperbolic/Kirchhoff.lean`)

## 5. Representation choices and points to note during review

- **Explicit $r \neq 0$ in Lemma 2 (`RadialIdentities.lean`):** Evans leaves $r \neq 0$ implicit in
  $\left(\frac{1}{r}\frac{d}{dr}\right)$ (and applies Lemma 2 only for $r > 0$ on pp. 75–77). Since
  `1 / 0 = 0` in Lean, `(hr : r ≠ 0)` is stated explicitly in
  `iteratedDeriv_two_radialInvDeriv_iterate` and `radialInvDeriv_iterate_pow_mul`. Note that at
  $r = 0$ with $k = 1$ and $\phi(r) = 1$, the left-hand side of Lemma 2 (i) is
  $\frac{d^2}{dr^2}(r)\big|_{r = 0} = 0$ (matching the right-hand side only by coincidence of
  `1 / 0 = 0`), while for Lemma 2 (ii) at $r = 0$ with $k = 2$ and $\phi(r) = 1$,
  `(radialInvDeriv (fun s => s ^ 3)) 0 = (1 / 0) * 0 = 0` matches $\sum_{j=0}^1 \beta_j^2 \cdot 0^{j+1} \phi^{(j)}(0) = 0$
  only through junk division `1 / 0 = 0`; requiring `r ≠ 0` avoids relying on `1 / 0 = 0`.
- **Outer vs. inner derivatives in Lemma 2:** In Lemma 2, $\left(\frac{1}{r}\frac{d}{dr}\right)^m$
  is iterated composition of the weighted operator `radialInvDeriv` (`radialInvDeriv^[m]`), whereas
  the unweighted derivatives $\frac{d^2}{dr^2}$ in (i) and $\phi^{(j)}$ in (ii) are stated with
  `iteratedDeriv 2` and `iteratedDeriv j` as requested in `TASK.md`.
- **Unit-sphere representation of `kirchhoff`:** Defining `kirchhoff` over `sphere 0 1` via
  $y = x + t z$ agrees identically with Evans (22) for every $t > 0$ (since $y - x = t z$ on
  $\partial B(x, t)$) and avoids an artificial $1 / t^2$ surface-area division at $t = 0$, allowing
  $C^2$ regularity up to $t = 0$ (`ContDiffOn ℝ 2 ... (univ ×ˢ Ici 0)`) to be stated directly on the
  single formula without piecewise branching at $t = 0$.
