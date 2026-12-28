# Fidelity Audit: Static-Viscous-Rate-Convex-Averages

- **Note:** `Static-Viscous-Rate-Convex-Averages` (`vault/PDEBase/HamiltonJacobi/Static-Viscous-Rate-Convex-Averages.md`)
- **Target:** `PDEBase.HamiltonJacobi.tran_theorem_1_47`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscousAdjoint` (`Challenges/PDEBase/HamiltonJacobi/StaticViscousAdjoint.lean`)
- **Fingerprint:** `e25009758fd9158a99930393b50e6593b1fb6ca33c7f760f32f7325f06987729`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications* (`literature/books/Tran2021/chapter1-HJ.tex`), Theorem 1.47 (`Rate of convergence for static problem convex`, lines 2419–2428; proof lines 2475–2499), problems `Lec11S` and `Lec11Svarepsilon` (lines 2248–2254), standing hypotheses `Lec11-coercivity of H` (lines 2257–2264) and `Lec11-convexity of H` (lines 2410–2416), and notations in `literature/books/Tran2021/appendix-HJ-notions.tex` (lines 23–27, 36–39, 74–92).

## Premises from the source

1. **Dimension and space:** Standing dimension $n \in \mathbb{N}$ with $n \ge 1$ on $\mathbb{R}^n$ equipped with Euclidean norm $|p|$ and Euclidean inner product (`appendix-HJ-notions.tex`, lines 23–27, 36–39).
2. **`Lec11-coercivity of H` (`chapter1-HJ.tex`, lines 2257–2264):**
   - $H \in C^\infty(\mathbb{R}^n \times \mathbb{R}^n)$;
   - $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for each $R > 0$;
   - $\exists C > 0$ such that $|D_x H(x, p)| \le C(1 + |p|)$ for all $(x, p) \in \mathbb{R}^n \times \mathbb{R}^n$;
   - $\lim_{|p|\to\infty} H(x, p)/|p| = \infty$ uniformly for $x \in \mathbb{R}^n$.
3. **`Lec11-convexity of H` (`chapter1-HJ.tex`, lines 2410–2416):**
   - $\exists \theta > 0$ such that $D^2_{pp} H(x, p) \ge \theta I_n$ for all $(x, p) \in \mathbb{R}^n \times \mathbb{R}^n$;
   - $D^2_{xx} H, D^2_{xp} H, D^2_{pp} H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for each $R > 0$.
4. **Averaging kernel (`chapter1-HJ.tex`, line 2421):** A fixed $r \in C_c^\infty(\mathbb{R}^n, [0, \infty))$ with $\int_{\mathbb{R}^n} r(x)\,dx = 1$.
5. **Solutions (`chapter1-HJ.tex`, lines 2248–2254, 2422–2423):** For each $\varepsilon \in (0, 1)$, $u^\varepsilon$ is the unique smooth solution of $u^\varepsilon + H(x, Du^\varepsilon) = \varepsilon \Delta u^\varepsilon$ in $\mathbb{R}^n$, and $u$ is the unique Lipschitz viscosity solution of $u + H(x, Du) = 0$ in $\mathbb{R}^n$.
6. **Conclusion (`chapter1-HJ.tex`, lines 2424–2427):** There exists $C > 0$ independent of $\varepsilon \in (0, 1)$ (and, from the proof via Lemma 1.48, independent of $r$ and $y$) such that for every $y \in \mathbb{R}^n$,
   $$\left|\int_{\mathbb{R}^n} (u^\varepsilon(x) - u(x))\,r(x + y)\,dx\right| \le C\left(1 + \|Dr\|_{L^1(\mathbb{R}^n)}\right)^{1/2} \varepsilon.$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` | `source` | Dimension of ambient Euclidean space `Eucl n = EuclideanSpace ℝ (Fin n)`. |
| `H : Eucl n → Eucl n → ℝ` | `source` | Hamiltonian $H(x, p)$. |
| `hn : 0 < n` | `standing` | Dimension $n \ge 1$ (`appendix-HJ-notions.tex`, lines 23–27). |
| `hH_smooth : ContDiff ℝ (↑⊤) (hamF H)` | `source` | $H \in C^\infty(\mathbb{R}^n \times \mathbb{R}^n)$ (`chapter1-HJ.tex`, line 2259); `(⊤ : ℕ∞)` coerced to `WithTop ℕ∞` denotes $C^\infty$ rather than analyticity. |
| `hH.contDiff : ContDiff ℝ 3 (hamF H)` (field of `IsBoundedHamiltonian 3 H`) | `source` | Smoothness of order 3, directly implied by `hH_smooth`. |
| `hH.bounded` (field of `IsBoundedHamiltonian 3 H`: `∀ R, ∃ C, ∀ x p, ‖p‖ ≤ R → ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (hamF H) (x, p)‖ ≤ C`) | `ruled (docs/TRAN2021_PLAN.md section 14, owner decision of 30 November 2026; plan.md section 7, restricted statements)` | Orders 0, 1, 2 on slabs follow from `Lec11-coercivity of H` and `Lec11-convexity of H`; order 3 is stronger than $D^2 H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ as decided on 30 November 2026, matching approved `Bounded-Hamiltonian`, `Static-Vanishing-Viscosity`, and `Static-Viscous-Rate`, and explicitly disclosed in Statement and Fidelity. |
| `hH_dx : ∃ C₁, ∀ x p, ‖fderiv ℝ (fun y => H y p) x‖ ≤ C₁ * (1 + ‖p‖)` | `source` | Linear growth bound on $D_x H$ (`chapter1-HJ.tex`, line 2260); operator norm on `Eucl n` equals the Euclidean norm of $D_x H(x, p)$. |
| `hH_sup : ∀ K, ∃ R, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p` | `source` | Uniform superlinearity (`chapter1-HJ.tex`, line 2261), equivalent to $\lim_{\lVert p\rVert \to \infty} H(x, p)/\lVert p\rVert = \infty$ uniformly in $x$. |
| `θ : ℝ` | `source` | Uniform convexity constant (`chapter1-HJ.tex`, line 2416). |
| `hθ : 0 < θ` | `source` | Strict positivity $\theta > 0$ (`chapter1-HJ.tex`, line 2416). |
| `hH_conv : ∀ x p ξ, θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (H x)) p ξ ξ` | `source` | Uniform convexity $D^2_{pp} H(x, p) \ge \theta I_n$ (`chapter1-HJ.tex`, line 2412). |
| `r : Eucl n → ℝ`, `ContDiff ℝ (↑⊤) r`, `HasCompactSupport r`, `∀ x, 0 ≤ r x`, `∫ x, r x = 1` (in Conjunct 3) | `source` | Smooth compactly supported nonnegative kernel $r \in C_c^\infty(\mathbb{R}^n, [0, \infty))$ of mass 1 (`chapter1-HJ.tex`, line 2421). |
| `ε : ℝ`, `0 < ε` (in Conjuncts 2 and 3) | `source` | Positive viscosity parameter (`chapter1-HJ.tex`, line 2422). |
| `ε * n ≤ 1` (in Conjuncts 2 and 3) | `ruled (paper_registry/misprints/Tran2021.md row 30; docs/TRAN2021_PLAN.md section 16, owner decision of 7 December 2026; plan.md section 7, restricted statements)` | Restricts $\varepsilon$ to the Bernstein range $(0, 1/n]$ instead of $(0, 1)$, matching approved `Static-Vanishing-Viscosity` and `Static-Viscous-Rate` and explicitly disclosed in Statement and Fidelity. |
| `w : Eucl n → ℝ`, `ContDiff ℝ 2 w`, `∃ C, ∀ x, abs (w x) ≤ C`, `∃ G, ∀ x, ‖gradient w x‖ ≤ G`, static viscous PDE (in Conjunct 3) | `source` | Bounded $C^2$ solution with bounded gradient solving $w + H(x, Dw) - \varepsilon \Delta w = 0$ (`chapter1-HJ.tex`, lines 2253, 2267–2270, 2422); relaxing smoothness of $w$ from $C^\infty$ to $C^2$ strengthens the implication. |
| `u : Eucl n → ℝ`, `Continuous u`, `∃ C, ∀ x, abs (u x) ≤ C`, `IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u` via `frechetSuperdiffWithin` and `frechetSubdiffWithin` (in Conjunct 3) | `source` | Viscosity solution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$ (`chapter1-HJ.tex`, Definition 1.9 and lines 2249, 2423); quantifying over bounded continuous viscosity solutions rather than Lipschitz ones strengthens the implication, and on the open set `Set.univ` relative Fréchet differentials coincide with Tran's ambient Fréchet differentials. |
| `y : Eucl n` (in Conjunct 3) | `source` | Translation point $y \in \mathbb{R}^n$ (`chapter1-HJ.tex`, line 2424). |

## Constant and witness dependence

- In Conjunct 3, `C ≥ 0` is quantified before `r, ε, w, u, y`, so `C` depends only on `n, H, θ` and is independent of `r, ε, w, u, y`. This matches Tran's proof via Lemma 1.48 (`chapter1-HJ.tex`, lines 2441–2499) and is strictly stronger than Tran's literal text order fixing `r` before `C`. Requiring `0 ≤ C` rather than `0 < C` is equivalent because `Real.sqrt (1 + ∫ x, ‖fderiv ℝ r x‖) * ε > 0`.
- Conjuncts 1 and 2 assert the existence of the static viscosity solution `u` (depending on `n, H`) and the viscous solution `w` (depending on `n, H, ε`), matching the owner's 29 November 2026 ruling (`docs/TRAN2021_PLAN.md` §14) that existence is proved rather than assumed as an unproved premise.

## Source vs. note and note vs. Lean

- **Source vs. note:** The note states Theorem 1.47 faithfully (`chapter1-HJ.tex`, lines 2419–2428, together with `Lec11-coercivity of H` and `Lec11-convexity of H`), explicitly disclosing in Statement and Fidelity the two ruled restrictions (`IsBoundedHamiltonian 3 H` and $\varepsilon n \le 1$), the independence of $C$ from $r$ and $y$, the two existence conclusions (Conjuncts 1 and 2), and the broader uniqueness classes for $w$ and $u$. Minor editorial observation: Fidelity item 1 cites proof lines `2468–2493` (and lines `2256–2262`, `2409–2415`, `2247–2254`), whereas in `chapter1-HJ.tex` the proof of Theorem 1.47 runs lines `2475–2499`; this does not affect the Statement or mathematical fidelity.
- **Note vs. Lean:** The Statement matches `PDEBase.HamiltonJacobi.tran_theorem_1_47` in `Challenges/PDEBase/HamiltonJacobi/StaticViscousAdjoint.lean` across all binders, quantifiers, and all three conjuncts:
  - `ContDiff ℝ (↑⊤)` matches $C^\infty$;
  - `IsBoundedHamiltonian 3 H` matches `[[Bounded-Hamiltonian|bounded Hamiltonian of order 3]]`;
  - `hH_dx`, `hH_sup`, and `hH_conv` match the gradient growth, uniform superlinearity, and uniform convexity hypotheses;
  - Conjuncts 1 and 2 match existence of bounded continuous `u` and bounded $C^2$ `w` with bounded gradient for `0 < ε` and `ε * n ≤ 1`;
  - Conjunct 3 matches `abs (∫ x, (w x - u x) * r (x + y)) ≤ C * Real.sqrt (1 + ∫ x, ‖fderiv ℝ r x‖) * ε`.

## Mathematical truth and proof sketch

1. By `hH_dx` and `hH_sup`, $H$ satisfies `IsCoercivePhi H`, because $\frac{1}{2}H(x,p)^2 + D_x H(x,p)\cdot p \ge \frac{1}{2}K^2 \|p\|^2 - C_1(1 + \|p\|)\|p\| \to \infty$ as $\|p\| \to \infty$. Together with `hH`, `tran_corollary_1_28` yields Conjunct 1 (existence and uniqueness among bounded continuous functions of the Lipschitz viscosity solution $u$) and Conjunct 2 (for $0 < \varepsilon$ with $\varepsilon n \le 1$, existence and uniqueness among bounded $C^2$ functions with bounded gradient of $w = u^\varepsilon$, with $\|Du^\varepsilon\|_\infty \le R_0$ independent of $\varepsilon$), as well as uniform convergence $u^\delta \to u$ on $\mathbb{R}^n$ as $\delta \to 0^+$.
2. For each $\delta \in (0, 1/n]$, interior elliptic $W^{2,p}$ regularity, Morrey embedding, and Schauder estimates applied to $\delta \Delta u^\delta = u^\delta + H(x, Du^\delta)$ using `IsBoundedHamiltonian 3 H` bootstrap $u^\delta$ to $C^{4,\alpha}_b(\mathbb{R}^n)$. By the Implicit Function Theorem applied to $\mathcal{F}(\delta, \varphi) = \varphi + H(x, D\varphi) - \delta \Delta\varphi$ (whose linearization $\mathcal{L}^\delta$ is invertible from $C^{2,\alpha}_b(\mathbb{R}^n)$ to $C^{0,\alpha}_b(\mathbb{R}^n)$), $\delta \mapsto u^\delta$ is $C^1$ on $(0, 1/n]$ with $v^\delta := \partial_\delta u^\delta \in C^{2,\alpha}_b(\mathbb{R}^n)$ solving $\mathcal{L}^\delta[v^\delta] = \Delta u^\delta$.
3. For fixed $r \in C_c^\infty(\mathbb{R}^n, [0, \infty))$ with $\int r = 1$ and $y \in \mathbb{R}^n$, the adjoint equation $\sigma^\delta - \operatorname{div}(D_p H(x, Du^\delta)\sigma^\delta) - \delta \Delta \sigma^\delta = r(\cdot + y)$ admits a nonnegative integrable smooth solution $\sigma^\delta$ with $\int_{\mathbb{R}^n} \sigma^\delta\,dx = 1$.
4. Testing the adjoint equation with $\chi_R v^\delta$ (where $\chi_R(x) = \chi(x/R)$ is a smooth radial cutoff) and letting $R \to \infty$ gives $\int_{\mathbb{R}^n} v^\delta(x) r(x + y)\,dx = \int_{\mathbb{R}^n} \Delta u^\delta(x) \sigma^\delta(x)\,dx$. By Cauchy–Schwarz, $\int \sigma^\delta = 1$, $|\Delta u^\delta|^2 \le n \sum_{i,j} (u^\delta_{x_i x_j})^2$, and Lemma 1.48 (`tran_lemma_1_48`),
   $$\left|\frac{d}{d\delta}\int_{\mathbb{R}^n} u^\delta(x) r(x + y)\,dx\right| = \left|\int_{\mathbb{R}^n} v^\delta(x) r(x + y)\,dx\right| \le \sqrt{n C_{1.48}}\,\bigl(1 + \|Dr\|_{L^1(\mathbb{R}^n)}\bigr)^{1/2}$$
   for all $\delta \in (0, \varepsilon]$.
5. Since $u^\delta \to u$ uniformly on $\mathbb{R}^n$ as $\delta \to 0^+$ and $r(\cdot + y)$ has compact support, integrating over $(\eta, \varepsilon]$ and letting $\eta \to 0^+$ yields $\left|\int_{\mathbb{R}^n} (u^\varepsilon(x) - u(x)) r(x + y)\,dx\right| \le C\,(1 + \|Dr\|_{L^1(\mathbb{R}^n)})^{1/2}\,\varepsilon$ with $C = \sqrt{n C_{1.48}}$ independent of $r, \varepsilon, w, u, y$.

## Vacuity, junk values, readability, and mechanical warnings

- **Vacuity:** Non-vacuous. Take $H(x, p) = \frac{1}{2}\|p\|^2$ (satisfying all hypotheses with $\theta = 1$), where $u = 0$ and $w = 0$. Moreover, Conjuncts 1 and 2 establish existence of $u$ and $w$ for every admissible $H$, so Conjunct 3 is universally non-vacuous.
- **Junk values:** Both $w - u$ and $r$ are continuous and $r(\cdot + y)$ has compact support, so $(w - u) * r(\cdot + y)$ and `‖fderiv ℝ r‖` are continuous with compact support and hence genuinely integrable. Since `0 ≤ ∫ x, ‖fderiv ℝ r x‖`, the radicand satisfies `1 + ∫ x, ‖fderiv ℝ r x‖ ≥ 1 > 0`, so `Real.sqrt` takes no junk value. All derivatives of `hamF H`, `w`, and `r` are at points of guaranteed smoothness (`C^∞` or `C^2`).
- **Readability:** Standard PDE formulation in `EuclideanSpace ℝ (Fin n)`.
- **Mechanical warnings:** `mfg.py coherence` ran cleanly with `1400 notes, 0 problems` and no warnings.

Verdict: PASS
