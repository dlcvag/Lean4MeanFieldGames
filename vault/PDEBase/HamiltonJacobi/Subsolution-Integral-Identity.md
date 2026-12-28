---
type: "theorem"
title: "Integral inequality for Hamilton–Jacobi subsolutions on the torus"
summary: "For an increasing C2 function φ and a periodic C2 subsolution u ≥ 0 of -u_t + (1/γ)|Du|^γ + V ≤ Δu, -d/dt ∫ φ(u) + ∫ [(1/γ) φ'(u)|Du|^γ + φ''(u)|Du|²] ≤ ∫ |V| φ'(u) (GPV Lemma 3.17 with the factor 1/γ of (3.27)); without that factor the printed inequality fails."
tags: ["pde", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.subsolution_integral_identity", "PDEBase.HamiltonJacobi.gpv_lemma_3_17_printed_false"]
challenge: "Challenges.PDEBase.HamiltonJacobi.SubsolutionIntegralIdentity"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Points of space-time are written $(t, x)$ with $x \in \mathbb{R}^d$.

1. Let $d \in \mathbb{N}$, $T > 0$, $\gamma > 0$, and let $\varphi : \mathbb{R} \to \mathbb{R}$ be $C^2$ and nondecreasing. Let $u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be $C^2$, with $u(t, \cdot)$ $\mathbb{Z}^d$-periodic ([[Smooth-Periodic-Function]]) and $u \ge 0$ for $t \in [0, T]$, and let $V$ be continuous on $[0, T] \times \mathbb{R}^d$. Suppose that for $t \in (0, T)$ and all $x$
$$
-\partial_t u(t, x) + \tfrac1\gamma\|D_x u(t, x)\|^\gamma + V(t, x) \le \sum_{i=1}^d \partial_{x_i}^2 u(t, x).
$$
Let $Q = (0, 1]^d$ ([[Torus-Measure]]). Then for every $t \in (0, T)$ the function $s \mapsto \int_Q \varphi(u(s, x))\,dx$ has derivative $\int_Q \varphi'(u(t, x))\,\partial_t u(t, x)\,dx$ at $t$, and
$$
-\frac{d}{dt}\int_Q \varphi(u)\,dx + \int_Q\Bigl(\tfrac1\gamma\varphi'(u)\|D_x u\|^\gamma + \varphi''(u)\|D_x u\|^2\Bigr)dx \le \int_Q |V|\,\varphi'(u)\,dx,
$$
all functions being evaluated at time $t$.
2. The inequality without the factor $\frac1\gamma$ is false, already for $d = 1$: it is not true that for all $T > 0$, $\gamma > 1$, $\varphi$, $u$ and $V$ satisfying the hypotheses of item 1 (with $\gamma > 1$, as in the book) and every $t \in (0, T)$,
$$
-\frac{d}{dt}\int_Q \varphi(u)\,dx + \int_Q\Bigl(\varphi'(u)\|D_x u\|^\gamma + \varphi''(u)\|D_x u\|^2\Bigr)dx \le \int_Q |V|\,\varphi'(u)\,dx.
$$
Under these hypotheses the derivative exists, by item 1.

## Why it matters

Testing the Hamilton–Jacobi inequality with $\varphi'(u)$ gives integral control of $|Du|^\gamma$ and $|Du|^2$ weighted by derivatives of $\varphi$. With $\varphi(u) = e^{\lambda u}$ it gives GPV's $L^q$ bounds for subsolutions (Proposition 3.18), the diffusion mechanism of integrability, as opposed to the optimal-control mechanism of [[Subsolution-Control-Bound]].

## Proof idea

Differentiate under the integral sign (everything is $C^2$ and the cell is bounded). Multiply the inequality by $\varphi'(u) \ge 0$ and integrate over $Q$. Periodic integration by parts gives $\int_Q \varphi'(u)\Delta u = -\int_Q\varphi''(u)\|Du\|^2$, and $-V\varphi'(u) \le |V|\varphi'(u)$. For item 2, take $T = 1$, $\gamma = 2$, $\varphi(r) = r$, $u(t, x) = 6 + 5\sin(2\pi x)$ and $V(t, x) = -20\pi^2\sin(2\pi x) - 50\pi^2\cos^2(2\pi x)$. Then $u \ge 1$, $u$ and $V$ are smooth and periodic, and $-u_t + \frac12 u_x^2 + V = -20\pi^2\sin(2\pi x) = u_{xx}$ at every time, so every hypothesis holds. At $t = \frac12$ the printed left side is $\int_Q u_x^2 = 100\pi^2\int_Q\cos^2(2\pi x)\,dx = 50\pi^2$, and the right side is $\int_Q |V| \le \int_Q (20\pi^2 + 50\pi^2\cos^2(2\pi x))\,dx = 45\pi^2$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §3.4, (3.27) (printed p. 27) and Lemma 3.17 (printed p. 30).
2. Differences from the source:
   - **The factor $\frac1\gamma$.** The display of Lemma 3.17 has $\varphi'(u)|Du|^\gamma$ where (3.27) and the proof ("multiplying (3.27) by $\varphi'(u)$") give $\frac1\gamma\varphi'(u)|Du|^\gamma$. Item 1 uses the reading with $\frac1\gamma$; item 2 shows that the display as printed is false for $\gamma = 2$. This is row 3 of `paper_registry/misprints/GomesPimentelVoskanyan2016.md` and the finding `GPV-3-17-FACTOR` of `paper_registry/GomesPimentelVoskanyan2016.toml`.
   - Item 2 is the negation of the printed display with all of the lemma's hypotheses, in the setting of item 1 and with the book's $\gamma > 1$: its witness is a subsolution on the whole time interval, nonnegative, periodic and $C^2$, with continuous $V$. It refutes the lemma as printed in dimension $1$, which suffices since the book states it for every $d$. (Until 12 December 2026 item 2 checked the printed inequality only at one time, for a function that is not a subsolution on any time interval; the Codex audit objected, and the witness was replaced.)
   - The book's $u$ is defined on $\mathbb{T}^d \times [0, T]$ and $V = V(x)$ in (3.27) but $V(x, t)$ in the lemma; the Lean takes $u \in C^2(\mathbb{R} \times \mathbb{R}^d)$, periodic and nonnegative for $t \in [0, T]$, $V(t, x)$ continuous on $[0, T] \times \mathbb{R}^d$, and $\gamma > 0$; "increasing" is read as nondecreasing. Points are ordered $(t, x)$.
   - The derivative $\frac{d}{dt}\int\varphi(u)$ is proved to exist, with the formula, at interior times $t \in (0, T)$.
3. Vacuity check: $u$ is $C^2$, so $\partial_t u$, $D_x u$ and the second derivatives are genuine; $\varphi$ is $C^2$, so $\varphi'$ and $\varphi''$ are genuine. The integrands are continuous and the cell bounded, so no integral is a junk value. $\|D_x u\|^\gamma$ is a real power of a nonnegative number. The hypotheses of item 1 are satisfiable ($u$ constant, $V \le 0$ constant, any $\varphi$), and item 2 is proved with an explicit witness satisfying every hypothesis.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.SubsolutionIntegralIdentity`

**Lean:** `PDEBase.HamiltonJacobi.subsolution_integral_identity`, in `PDEBase.HamiltonJacobi.SubsolutionIntegralIdentity`

```lean
PDEBase.HamiltonJacobi.subsolution_integral_identity {d : ℕ} {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
  {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_mono : Monotone φ) {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hu : ContDiff ℝ 2 u)
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => u (t, x))
  (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ u (t, x))
  {V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hV_cont : ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ))
  (hsub :
    ∀ t ∈ Set.Ioo 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => u (s, x)) t + 1 / γ * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (AnalysisBase.Domains.partialDeriv i fun y => u (t, y)) x)
  {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
  HasDerivAt
      (fun s =>
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, φ (u (s, x)))
      (∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        deriv φ (u (t, x)) * deriv (fun s => u (s, x)) t)
      t ∧
    -deriv
            (fun s =>
              ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                φ (u (s, x)))
            t +
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          1 / γ * deriv φ (u (t, x)) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ +
            deriv (deriv φ) (u (t, x)) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ 2 ≤
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        |V (t, x)| * deriv φ (u (t, x))
```

**Proof record:** [[Subsolution-Integral-Identity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
