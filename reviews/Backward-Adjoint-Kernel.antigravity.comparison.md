# Fidelity audit: `Backward-Adjoint-Kernel`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Backward-Adjoint-Kernel.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsBackwardAdjointKernel` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:114-130`)
- **Challenge:** none (library specification definition in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.2, equation `eq:sig` (lines 1336–1350) and its integrated form in Theorem 7.29 (lines 1395–1399), with owner decision 8 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 306–335, 890)
- **Misprints checked:** `paper_registry/misprints/Tran2021.md` row 71 (line 1363 writes `D_pH(x, w^ε, Dw^ε)` in Lemma 7.28's proof; this definition uses `D_pH(x, Dw)` as printed in `eq:sig`)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `edee24f96ffe6f361180ec6474146d6daa92f368b21fb4f0634235741ae64996`
- **Date:** 2026-12-13

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.2 (lines 1336–1350, 1395–1399):
- Given a static Hamiltonian $H : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$, a viscosity parameter $\varepsilon > 0$, a solution $w^\varepsilon$ of the regularized Cauchy problem `eq:C1` on $\mathbb{T}^n \times (0, 1)$, and a point $x_0 \in \mathbb{T}^n$, the backward adjoint equation `eq:sig` is
  $$-\varepsilon \sigma^\varepsilon_t - \operatorname{div}\bigl(D_p H(x, Dw^\varepsilon)\sigma^\varepsilon\bigr) = \varepsilon^4 \Delta \sigma^\varepsilon \quad \text{in } \mathbb{T}^n \times (0, 1), \qquad \sigma^\varepsilon(x, 1) = \delta_{x_0}.$$
- Tran notes $\sigma^\varepsilon > 0$ on $\mathbb{T}^n \times (0, 1)$ (unit mass at each time is stated separately as Lemma 7.28). Integrating `eq:sig` against a spatially $\mathbb{Z}^n$-periodic $C^2$ test function $\varphi(x, t)$ over $\mathbb{T}^n \times (0, 1)$ and integrating by parts in $t$ and $x$ yields the space-time weak formulation (generalizing lines 1396–1399 to time-dependent $\varphi$):
  $$\int_0^1 \!\! \int_{\mathbb{T}^n} \sigma^\varepsilon(x, t) \bigl(\varepsilon \varphi_t + D_p H(x, Dw^\varepsilon) \cdot D\varphi - \varepsilon^4 \Delta \varphi\bigr)\,dx\,dt = \varepsilon \varphi(x_0, 1) - \varepsilon \int_{\mathbb{T}^n} \sigma^\varepsilon(x, 0)\varphi(x, 0)\,dx.$$

## Binder and parameter table

Every binder of `PDEBase.HamiltonJacobi.IsBackwardAdjointKernel` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:114-130`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$ via `euclideanCell n = (0, 1]ⁿ`). |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Static Hamiltonian $H(x, p)$ (`chapter-weakkam.tex`, line 1343; totalized outside `hamOfTonelli L`, disclosed in `## Statement`). |
| `(ε : ℝ)` | `source` | Viscosity parameter $\varepsilon$ (`eq:sig`, line 1343; totalized outside $\varepsilon > 0$, with $\varepsilon = 0$ degeneracy explicitly disclosed in `## Statement`). |
| `(w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)` | `source` | Solution $w^\varepsilon$ of `eq:C1` (`eq:sig`, line 1343; totalized outside smooth solutions, disclosed in `## Statement`). |
| `(x₀ : EuclideanSpace ℝ (Fin n))` | `source` | Terminal pole $x_0 \in \mathbb{T}^n$ lifted to $\mathbb{R}^n$ (`eq:sig`, line 1344). |
| `(σ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)` | `source` | Candidate backward adjoint kernel $\sigma^\varepsilon$ (`eq:sig`, lines 1343–1344). |

## Separate definition verdicts

1. **Body — PASS:**
   `ContinuousOn σ (univ ×ˢ Ico 0 1) ∧ (∀ t ∈ Ico (0 : ℝ) 1, IsPeriodic (fun x => σ (x, t))) ∧ (∀ x, ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ σ (x, t)) ∧ IntegrableOn σ (euclideanCell n ×ˢ Ioo 0 1) ∧ ∀ φ, ContDiff ℝ 2 φ → (∀ t, IsPeriodic (fun x => φ (x, t))) → ∫ t in (0 : ℝ)..1, ∫ x in euclideanCell n, σ (x, t) * (ε * deriv (fun s => φ (x, s)) t + inner ℝ (gradient (H x) (gradient (fun y => w (y, t)) x)) (gradient (fun y => φ (y, t)) x) - ε ^ 4 * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => φ (y, t))) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) = ε * φ (x₀, 1) - ε * ∫ x in euclideanCell n, σ (x, 0) * φ (x, 0)`.
   - All five conjuncts match `eq:sig` under space-time integration by parts verbatim (exact signs and powers $\varepsilon, \varepsilon^4$; $D_p H$ written via `gradient` per owner decision 8). Unit mass at each time is intentionally kept separate as Lemma 7.28 (`Backward-Adjoint-Kernel-Mass`), and strict positivity on `(0, 1)` is asserted in `Backward-Adjoint-Kernel-Existence`.
2. **Carrier / type — PASS:**
   - `Prop` predicate on `(H, ε, w, x₀, σ)` with torus functions modeled as $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$ (`euclideanCell n`), leaving `σ (·, 1)` unconstrained because the Dirac terminal condition $\delta_{x_0}$ is encoded directly in $\varepsilon \varphi(x_0, 1)$.
3. **Well-defined independently of representatives — PASS:**
   - Because every test function $\varphi(\cdot, t)$ is $\mathbb{Z}^n$-periodic, shifting $x_0$ by any $k \in \mathbb{Z}^n$ leaves $\varphi(x_0, 1)$ unchanged, and translating the fundamental domain `(0, 1]ⁿ` leaves integrals of $\mathbb{Z}^n$-periodic functions invariant.
4. **Characterizes what the source means — PASS:**
   - For $\varepsilon > 0$, `H = hamOfTonelli L`, and `w` a `Regularized-Cauchy-Solution`, the predicate characterizes weak nonnegative solutions of `eq:sig` with terminal value $\delta_{x_0}$ (yielding unit mass at all $t \in (0, 1)$ in Lemma 7.28 and supplying the weak test identities of Theorems 7.29 and 7.30). Explicitly discloses in `## Statement` that outside this regime (e.g. $\varepsilon = 0$, where both sides vanish and $\sigma = 0$ satisfies the predicate) the totalized predicate carries no PDE meaning of its own. The periodized Gaussian kernel example in `## Fidelity` item 4 for $H(x, p) = \lvert p \rvert^2$, $w = 0$ (diffusivity $\varepsilon^3$, reversed time $s = \varepsilon^3(1 - t)$) checks out identically.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` is used. Values of $\sigma$ at $t \notin [0, 1)$ are ignored (in particular `t = 1` has measure zero in `∫ t in 0..1`). Requiring `IntegrableOn σ (euclideanCell n ×ˢ Ioo 0 1)` alongside `ContDiff ℝ 2 φ` ensures all integrals are genuine when `D_p H(x, Dw)` is bounded (as for `Regularized-Cauchy-Solution`). Potential junk gradients of `H`/`w` and the $\varepsilon = 0$ degeneracy on unconstrained inputs are explicitly disclosed in `## Statement`.

## Vault note and mechanical `mfg.py coherence` check

- `vault/PDEBase/HamiltonJacobi/Backward-Adjoint-Kernel.md` accurately presents every clause, sign, test-function space, integrability guard, and totalization caveat, and cites misprint row 71 cleanly.
- `python3 tools/mfg.py coherence` reports `coherence: 1531 notes, 0 problems` with zero mechanical warnings on `Backward-Adjoint-Kernel`.
