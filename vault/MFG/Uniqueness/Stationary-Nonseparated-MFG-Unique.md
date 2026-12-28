---
type: "theorem"
title: "Uniqueness of density and gradient for classical positive solutions of a non-separated stationary MFG system with supplied flux"
summary: "Project lemma: for a Hamiltonian H and an independently supplied flux DpH that are jointly strictly Lasry–Lions monotone on positive densities, two classical periodic solutions with positive continuous densities of a non-separated stationary system have the same density and the same gradient."
tags: ["mfg", "uniqueness", "stationary", "lasry-lions", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.stationary_nonseparated_mfg_unique"]
challenge: "Challenges.MFG.Uniqueness.StationaryDensity"
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d$ be a natural number, let $\gamma, \nu, \lambda_1, \lambda_2 \in \mathbb{R}$ (of any sign), let $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ be a function, let $D_p H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be a vector field (the flux), and let $V, G, u_1, u_2, m_1, m_2 : \mathbb{R}^d \to \mathbb{R}$. The flux $D_p H$ is supplied independently of $H$: it is not assumed to be the gradient of $H$ in $p$, and $H$ is not assumed differentiable. Both are defined for every real density value $r$, and the hypotheses below constrain them at $r \le 0$ too. Assume that:
- $u_1, u_2, m_1, m_2$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]], $u_1, u_2 \in C^2(\mathbb{R}^d)$, and $m_1, m_2, G$ are continuous with $m_1(x) > 0$ and $m_2(x) > 0$ for all $x \in \mathbb{R}^d$;
- whenever $u, m : \mathbb{R}^d \to \mathbb{R}$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] (with no sign or regularity condition), the compositions $x \mapsto H(x, D u(x), m(x))$ and $x \mapsto (D_p H(x, D u(x), m(x)))_i$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] for every $i \in \{1, \dots, d\}$, where $D u$ is the [[Euclidean-Spatial-Gradient|spatial gradient]] of $u$;
- whenever $u \in C^2(\mathbb{R}^d)$ and $m : \mathbb{R}^d \to \mathbb{R}$ is continuous, of any sign and not necessarily periodic, the same compositions are continuous;
- $(H, D_p H)$ satisfies the [[Lasry-Lions-Monotone-Condition|Lasry–Lions monotonicity condition]], and strictly so: for all $x, p_1, p_2 \in \mathbb{R}^d$ and all $r_1, r_2 > 0$ with $r_1 \ne r_2$ or $p_1 \ne p_2$,
$$
\bigl(-H(x, p_1, r_1) + H(x, p_2, r_2)\bigr)(r_1 - r_2)
+ \sum_{i=1}^d \bigl(r_1 (D_p H(x, p_1, r_1))_i - r_2 (D_p H(x, p_2, r_2))_i\bigr)(p_{1,i} - p_{2,i}) > 0;
$$
- $(\lambda_1 - \lambda_2)\bigl(\int_{(0,1]^d} m_1(x)\, dx - \int_{(0,1]^d} m_2(x)\, dx\bigr) = 0$ on the [[Torus-Measure|unit cell]] $(0, 1]^d$;
- for every $x \in \mathbb{R}^d$ and $k \in \{1, 2\}$, $\gamma u_k(x) - \nu \Delta u_k(x) + H(x, D u_k(x), m_k(x)) + \lambda_k = V(x)$, where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]];
- for every [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] $\varphi \in C^2(\mathbb{R}^d)$ and $k \in \{1, 2\}$,
$$
\int_{(0,1]^d} \Biggl(m_k(x)\Bigl(\gamma \varphi(x) - \nu \Delta \varphi(x) + \sum_{i=1}^d (D_p H(x, D u_k(x), m_k(x)))_i \, \partial_i \varphi(x)\Bigr) - G(x)\varphi(x)\Biggr)\, dx = 0,
$$
where $\partial_i$ is the $i$-th [[Smooth-Periodic-Function|coordinate partial derivative]].

Then $m_1(x) = m_2(x)$ and $D u_1(x) = D u_2(x)$ for every $x \in \mathbb{R}^d$.

The conclusion does not say that $u_1 = u_2$ or $\lambda_1 = \lambda_2$. It gives $u_1 - u_2 = c$ for a constant $c$, and then the Hamilton–Jacobi equations give $\gamma c + \lambda_1 - \lambda_2 = 0$; so $u_1 = u_2$ follows when $\gamma \ne 0$ and $\lambda_1 = \lambda_2$, but for $\gamma = 0$ adding a constant to $u_k$ changes neither equation, and for $\gamma \ne 0$ a constant can be traded against $\lambda_k$. The discounted problem is the case $\gamma > 0$, $\lambda_1 = \lambda_2 = 0$, where the mass condition holds trivially; the ergodic problem is the case $\gamma = 0$ with equal masses.

## Why it matters

It is the Lasry–Lions uniqueness argument for non-separated stationary mean-field games, in the classical setting with positive densities: it gives uniqueness of the density and of the feedback gradient, in both discounted and ergodic regimes, under hypotheses that are checked pointwise.

## Proof idea

By [[Stationary-Nonseparated-Lasry-Lions-Pairing]], the integral over $(0,1]^d$ of the continuous, periodic, nonnegative Lasry–Lions integrand vanishes. Therefore the integrand vanishes on the open cell $(0,1)^d$, and by continuity and periodicity it vanishes on all of $\mathbb{R}^d$. Strict Lasry–Lions monotonicity then forces $m_1(x) = m_2(x)$ and $D u_1(x) = D u_2(x)$ for every $x \in \mathbb{R}^d$.

## Fidelity

**Project lemma.** No source prints this statement. It is a uniqueness counterpart, in a classical setting, of the existence theory of Ferreira–Gomes–Üçer for the non-separated stationary problem; FGU has no uniqueness result, and says in its introduction that its methods establish existence only and that uniqueness "is not pursued here" (p. 1 of the local copy `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.pdf`, a review manuscript). FGU's Problem 1.1 (p. 2) is the first-order discounted system $-u - H(x, Du, m) + V(x) = 0$, $m - \operatorname{div}(m D_p H(x, Du, m)) - 1 = 0$ on $\mathbb{T}^d$; its Definition 1.2 (p. 2) defines strong solutions $(m, u) \in L^1 \times W^{1,1}$ with $m \ge 0$, the Hamilton–Jacobi equation as an inequality a.e. with equality a.e. on $\{m > 0\}$, and the transport equation tested against $C^\infty(\mathbb{T}^d)$ functions; and its standing Assumption 2.2, equation (2.1) (p. 5), is the non-strict monotonicity of [[Lasry-Lions-Monotone-Condition]] for a.e. $x$, with $D_p H$ the true momentum gradient and $H$, $D_p H$ continuous in $(p, m)$ (hypothesis (H1)). The previous locator "§2.4, p. 16" was wrong: FGU §2.4 is "Monotone Operator Theory". The docstring of the challenge target in `Challenges/MFG/Uniqueness/StationaryDensity.lean` still gives that locator and was not changed here. This note does not count toward FGU's coverage.

How the statement here differs from FGU's setting:

- **Independent flux.** $D_p H$ is not tied to $H$. For example, in dimension one take $H(p, r) = p^2/2 - r$ and $D_p H(p, r) = p + r/(1 + r^2)$, which are smooth in all real inputs, while $D_p H \ne \partial_p H = p$: at $r = 1$, $D_p H = p + 1/2$. The map $(r, p) \mapsto (-H, r\, D_p H) = (r - p^2/2,\ r p + r^2/(1 + r^2))$ has symmetric Jacobian part with diagonal $1, r$ and off-diagonal $r/(1 + r^2)^2$, which is positive definite for $r > 0$ (its determinant $r - r^2/(1 + r^2)^4$ is positive since $r/(1+r^2) \le 1/2$), so the pair is strictly Lasry–Lions monotone. With $u_1 = u_2 = 0$, $m_1 = m_2 = 1$, $\gamma = 1$, $\nu = 0$, $\lambda_1 = \lambda_2 = 0$, $V = -1$, $G = 1$ every hypothesis holds (the drift is the constant $1/2$, and $\int_{(0,1]} \tfrac12 \varphi' = 0$), although the drift is not the momentum derivative of $H$. So the theorem is about a supplied pair $(H, D_p H)$; the proof never uses a derivative relation between them. It applies to a Hamiltonian MFG when $D_p H$ is taken to be $\partial_p H$.
- **Strict monotonicity everywhere.** FGU's Assumption 2.2 is non-strict and for a.e. $x$. Here strict monotonicity is assumed at every $x$, for positive densities, whenever $(r_1, p_1) \ne (r_2, p_2)$. The non-strict hypothesis `hLL` (`IsLasryLionsMonotone H DpH`) is implied by `hLL_strict`, since the expression is $0$ when $r_1 = r_2$ and $p_1 = p_2$; both appear in the Lean signature.
- **Composition hypotheses at all real inputs.** The periodicity and continuity of $x \mapsto H(x, Du(x), m(x))$ and of the flux are required for every periodic, respectively continuous, $m$, including functions that vanish or are negative, although the theorem evaluates $H$ only at the positive densities $m_1, m_2$. They hold when $H$ and $D_p H$ are jointly continuous on $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}$ and $\mathbb{Z}^d$-periodic in $x$; they force, for instance, $x \mapsto H(x, 0, r)$ to be continuous and periodic for every real $r$ (take $u = 0$, $m \equiv r$). They exclude Hamiltonians that are singular at $r = 0$: $H(x, p, r) = |p|^2/2 - \log r$ with $D_p H = p$ is strictly Lasry–Lions monotone on positive densities, but no choice of its values at $r \le 0$ makes $x \mapsto H(x, 0, m(x))$ continuous for a continuous $m$ that vanishes at a point and is positive at points arbitrarily close to it, since $-\log m(x) \to \infty$ there, so this theorem does not apply to it. The same holds for congestion Hamiltonians such as $|p|^2/(2 r^\alpha)$. FGU assumes measurability in $x$ only.
- **Classical positive solutions.** $u_k \in C^2$, $m_k$ continuous and strictly positive everywhere, the Hamilton–Jacobi equation as an equality at every point, and the transport equation tested against periodic $C^2$ functions. FGU's strong solutions are in $L^1 \times W^{1,1}$ with $m \ge 0$ and complementarity on $\{m = 0\}$. This note proves nothing about such solutions.
- **Extra parameters.** The discount $\gamma$, the viscosity $\nu$, the constants $\lambda_k$ and the source term $G$ are arbitrary real parameters; FGU's Problem 1.1 is $\gamma = 1$, $\nu = 0$, $\lambda_k = 0$, $G = 1$ (after writing its system as $u + H - V = 0$ and $\int ((m - 1)\varphi + m D_p H \cdot D\varphi) = 0$). The condition $(\lambda_1 - \lambda_2)(\int m_1 - \int m_2) = 0$ is what cancels the constants in the pairing identity; it holds if $\lambda_1 = \lambda_2$ or if the masses are equal.

Vacuity check: all derivatives are genuine (`ContDiff ℝ 2` on $u_1, u_2$ and on the test functions), all integrands are continuous and periodic, hence bounded and genuinely integrable on `euclideanCell d`, so Lean's conventions for derivatives and integrals play no role. The hypotheses are satisfiable, with $D_p H$ the true gradient: $u_1 = u_2 = 0$, $m_1 = m_2 = 1$, $\gamma = 1$, $\nu = 0$, $\lambda_1 = \lambda_2 = 0$, $H(x, p, r) = \frac{1}{2}|p|^2 - r$, $D_p H(x, p, r) = p$, $V = -1$, $G = 1$ (no Lean example). The challenge target is in `Challenges/MFG/Uniqueness/StationaryDensity.lean`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.StationaryDensity`

**Lean:** `MFG.Uniqueness.stationary_nonseparated_mfg_unique`, in `MFG.Uniqueness.StationaryDensity`

```lean
MFG.Uniqueness.stationary_nonseparated_mfg_unique {d : ℕ} (γ ν : ℝ)
  (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
  (DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
  (V G u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
  (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁) (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂)
  (hm₁_per : AnalysisBase.Domains.IsPeriodic m₁) (hm₂_per : AnalysisBase.Domains.IsPeriodic m₂)
  (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂) (hm₁_cont : Continuous m₁)
  (hm₂_cont : Continuous m₂) (hm₁_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m₁ x)
  (hm₂_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m₂ x) (hG_cont : Continuous G)
  (hH_per :
    ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ),
      AnalysisBase.Domains.IsPeriodic u →
        AnalysisBase.Domains.IsPeriodic m →
          AnalysisBase.Domains.IsPeriodic fun x => H x (MFG.Uniqueness.spatialGrad u x) (m x))
  (hDpH_per :
    ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      AnalysisBase.Domains.IsPeriodic u →
        AnalysisBase.Domains.IsPeriodic m →
          AnalysisBase.Domains.IsPeriodic fun x =>
            (DpH x (MFG.Uniqueness.spatialGrad u x) (m x)).ofLp i)
  (hH_cont :
    ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ 2 u →
        Continuous m → Continuous fun x => H x (MFG.Uniqueness.spatialGrad u x) (m x))
  (hDpH_cont :
    ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      ContDiff ℝ 2 u →
        Continuous m → Continuous fun x => (DpH x (MFG.Uniqueness.spatialGrad u x) (m x)).ofLp i)
  (hLL : MFG.Uniqueness.IsLasryLionsMonotone H DpH)
  (hLL_strict :
    ∀ (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ),
      0 < r₁ →
        0 < r₂ →
          r₁ ≠ r₂ ∨ p₁ ≠ p₂ →
            0 <
              (-H x p₁ r₁ + H x p₂ r₂) * (r₁ - r₂) +
                ∑ i,
                  (r₁ * (DpH x p₁ r₁).ofLp i - r₂ * (DpH x p₂ r₂).ofLp i) * (p₁.ofLp i - p₂.ofLp i))
  (hlam_mass :
    (lam₁ - lam₂) *
        ((∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₁ x) -
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₂ x) =
      0)
  (hHJB₁ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      γ * u₁ x - ν * MFG.Uniqueness.spatialLaplacian u₁ x +
            H x (MFG.Uniqueness.spatialGrad u₁ x) (m₁ x) +
          lam₁ =
        V x)
  (hHJB₂ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      γ * u₂ x - ν * MFG.Uniqueness.spatialLaplacian u₂ x +
            H x (MFG.Uniqueness.spatialGrad u₂ x) (m₂ x) +
          lam₂ =
        V x)
  (hFP₁ :
    ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      AnalysisBase.Domains.IsPeriodic φ →
        ContDiff ℝ 2 φ →
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              m₁ x *
                  (γ * φ x - ν * MFG.Uniqueness.spatialLaplacian φ x +
                    ∑ i,
                      (DpH x (MFG.Uniqueness.spatialGrad u₁ x) (m₁ x)).ofLp i *
                        AnalysisBase.Domains.partialDeriv i φ x) -
                G x * φ x =
            0)
  (hFP₂ :
    ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      AnalysisBase.Domains.IsPeriodic φ →
        ContDiff ℝ 2 φ →
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              m₂ x *
                  (γ * φ x - ν * MFG.Uniqueness.spatialLaplacian φ x +
                    ∑ i,
                      (DpH x (MFG.Uniqueness.spatialGrad u₂ x) (m₂ x)).ofLp i *
                        AnalysisBase.Domains.partialDeriv i φ x) -
                G x * φ x =
            0) :
  m₁ = m₂ ∧ MFG.Uniqueness.spatialGrad u₁ = MFG.Uniqueness.spatialGrad u₂
```

**Proof record:** [[Stationary-Nonseparated-MFG-Unique.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Lasry-Lions-Monotone-Condition]]
- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
