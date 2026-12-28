# Fidelity audit: `Backward-Characteristic-Differentiability`

Rechecked on 13 December 2026 against fingerprint `2f015f2af4c624eb4a164599a87137c7ad09a76527d11eb21d1986e0a37124f7`: the note prose and challenge signature (`Challenges/PDEBase/Control/AubryLagrangian.lean:61–70`) are unchanged since `14c3be6a`. The fingerprint refreshed because the dependency `PDEBase.Control.IsCalibratedOn` was strengthened in commit `de41855ec` to include `Set.Icc a b ⊆ I` and `AbsolutelyContinuousOnInterval γ a b`, both of which hold automatically under `hξ : ContDiffOn ℝ 1 ξ (Set.Iic 0)` and `I = Set.Iic 0`. `mfg.py coherence` reports `coherence: 1517 notes, 0 problems` with zero mechanical warnings. Every binder row and verdict remains PASS.

- **Note:** `vault/PDEBase/Control/Backward-Characteristic-Differentiability.md`
- **Lean declaration:** `PDEBase.Control.differentiableAt_backwardCharacteristic`
- **Challenge module:** `Challenges/PDEBase/Control/AubryLagrangian.lean` (lines 61–70)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Theorem 7.6 (`thm: v is differentiable along backward char`, `literature/books/Tran2021/chapter-weakkam.tex`, lines 226–234; proof lines 236–279; identity `char` at lines 218–222), standing Tonelli assumption `eq: L weak KAM` (lines 24–30), and owner decisions 1, 2, and 6 in `docs/proposals/TRAN-CH7-STATEMENTS.md` (lines 883–884, 888).
- **Fingerprint:** `2f015f2af4c624eb4a164599a87137c7ad09a76527d11eb21d1986e0a37124f7`

## Source statement

Under Chapter 7's standing assumption `eq: H weak KAM` / `eq: L weak KAM` (`chapter-weakkam.tex`, lines 17–30), let $v \in \mathrm{Lip}(\mathbb{T}^n)$ be a solution of the cell problem $H(x, Dv(x)) = \overline{H}(0)$ in $\mathbb{T}^n$. For $x \in \mathbb{T}^n$, let $\xi : (-\infty, 0] \to \mathbb{T}^n$ be a $C^1$ backward characteristic of $v$ starting from $x$ ($\xi(0) = x$), i.e. satisfying `char`:
$$v(\xi(t_1)) - v(\xi(t_2)) = \int_{t_2}^{t_1} \bigl(L(\xi(t), \xi'(t)) + \overline{H}(0)\bigr)\,dt \qquad \text{for all } t_2 < t_1 \le 0.$$
Then $v$ is differentiable at $\xi(t)$ for all $t < 0$, and $Dv(\xi(t)) = D_v L(\xi(t), \xi'(t))$.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{θ : ℝ}` | `standing` | Uniform convexity/boundedness constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex`, lines 24–30). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Lagrangian $L(y, v)$ corresponding to $H$ (`chapter-weakkam.tex`, lines 18–30). |
| `hL.theta_pos : 0 < θ` | `standing` | $\theta > 0$ (`chapter-weakkam.tex`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | $\mathbb{Z}^n$-periodicity expressing $L$ on $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex`, line 27). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | Uniform strong convexity $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex`, line 28). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | Uniform Hessian upper bound $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex`, line 28). |
| `{c : ℝ}` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Level $c$, uniquely forced to $c = \overline{H}(0)$ by `(hu_cont, hu_per, hu)` witnessing `IsCellConstant (hamOfTonelli L) 0 c`. |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Cell solution $v$ lifted to $\mathbb{R}^n$. |
| `hu_cont : Continuous u` | `source` | Continuity of $u$ (weaker than $v \in \mathrm{Lip}(\mathbb{T}^n)$, equivalent under coercivity of `hamOfTonelli L`). |
| `hu_per : IsPeriodic u` | `source` | $\mathbb{Z}^n$-periodicity encoding $u$ on $\mathbb{T}^n$. |
| `hu : IsCellSolution (hamOfTonelli L) 0 c u` | `source` | Static viscosity solution of $H(x, Du) = c$ on $\mathbb{T}^n$ (`chapter-weakkam.tex`, line 228). |
| `{ξ : ℝ → EuclideanSpace ℝ (Fin n)}` | `source` | Backward characteristic $\xi$ lifted to $\mathbb{R}^n$ (`chapter-weakkam.tex`, lines 218, 229); because $x = \xi(0)$ appears nowhere else, no separate binder for $x$ is needed. |
| `hξ : ContDiffOn ℝ 1 ξ (Set.Iic 0)` | `source` | $\xi$ is $C^1$ on $(-\infty, 0]$ (`chapter-weakkam.tex`, line 218). |
| `hcal : IsCalibratedOn L c u ξ (Set.Iic 0)` | `source` | Identity `char` (`chapter-weakkam.tex`, lines 219–222); packaged as a `Spec/` definition per owner decision 6 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, line 888). |
| `{t : ℝ}` | `source` | Time parameter $t$ (`chapter-weakkam.tex`, line 230). |
| `ht : t < 0` | `source` | $t < 0$ (`chapter-weakkam.tex`, line 230). |

## Conclusion audit

- **Lean conclusion:** `DifferentiableAt ℝ u (ξ t) ∧ gradient u (ξ t) = DvL L (ξ t) (deriv ξ t)`.
- Matches "$v$ is differentiable at $\xi(t)$ for all $t < 0$, and $Dv(\xi(t)) = D_v L(\xi(t), \xi'(t))$" verbatim.
- Because `t < 0` sits in the interior of `Set.Iic 0` where `ContDiffOn ℝ 1 ξ (Set.Iic 0)` holds, `deriv ξ t` is the true ordinary derivative with no endpoint junk value.
- Inside `IsCalibratedOn L c u ξ (Set.Iic 0)`, the velocity is `derivWithin ξ (Set.Iic 0) s`, which equals `deriv ξ s` on $(-\infty, 0)$ and the left derivative at $0$ (agreeing with `ContDiffOn ℝ 1` right-hand restrictions), with explicit `IntervalIntegrable` on `[a, b]`.
- No existential constants appear in the conclusion.

## Mathematical truth, edge cases, and vacuity

- **Mathematical truth:** Under `hL`, `hamOfTonelli L` is continuous, $\mathbb{Z}^n$-periodic, and uniformly coercive, so `hu_cont`, `hu_per`, `hu` imply `u` is globally Lipschitz and in `periodicLipschitzSubsolutions (hamOfTonelli L) c`. Calibration `hcal` together with subsolution inequality along arbitrary smooth curves forces $\xi|_{[2t, 0]}$ to be a Tonelli action minimizer, hence $C^2$ and satisfying the Euler–Lagrange equation on $[2t, 0]$. Forming Tran's $C^1$ upper and lower comparison functions $\phi, \psi$ on $[2t, t]$ and $[t, 0]$ yields $\psi \le u \le \phi$ with equality at $\xi(t)$ and $D\phi(\xi(t)) = D\psi(\xi(t)) = D_v L(\xi(t), \xi'(t))$, establishing differentiability and gradient equality.
- **Edge cases ($n = 0$):** $\mathbb{R}^0 = \{0\}$, `u` is constant, `DifferentiableAt ℝ u 0` holds, and `gradient u 0 = 0 = DvL L 0 0`.
- **Non-vacuity:** Witnessed by $L(x, v) = \frac{1}{2}\|v\|^2$ ($\theta = 1$, $c = 0$, $u \equiv 0$, $\xi \equiv 0$), and non-trivially in $n = 1$ by $L(x, v) = \frac{1}{2}(v - 1)^2 + f'(x) v$ with $f(x) = \sin(2\pi x)$ ($\theta = 1$, $c = 0$, $u = f$, $\xi(t) = t$).
- **Note consistency:** `vault/PDEBase/Control/Backward-Characteristic-Differentiability.md` prose, metadata, and `## Fidelity` accurately reflect the Lean signature and Theorem 7.6.

Verdict: PASS
