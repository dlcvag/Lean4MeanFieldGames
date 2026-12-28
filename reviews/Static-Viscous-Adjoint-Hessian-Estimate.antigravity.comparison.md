# Fidelity Audit: Static-Viscous-Adjoint-Hessian-Estimate

- **Note:** `Static-Viscous-Adjoint-Hessian-Estimate` (`vault/PDEBase/HamiltonJacobi/Static-Viscous-Adjoint-Hessian-Estimate.md`)
- **Target:** `PDEBase.HamiltonJacobi.tran_lemma_1_48`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscousAdjoint` (`Challenges/PDEBase/HamiltonJacobi/StaticViscousAdjoint.lean`)
- **Fingerprint:** `e6ea1238fdd79b56717a25ba78a6b4b21ba16ee29685f4207c6be5879a595a26`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications* (`literature/books/Tran2021/chapter1-HJ.tex`), Lemma 1.48 (`lem: new estimate in convex setting`, lines 2441–2447; proof lines 2449–2469), adjoint equation `eq: sig-ep convex` (lines 2431–2439), Theorem 1.47 setting (lines 2408–2428), standing hypotheses `Lec11-coercivity of H` (lines 2257–2264) and `Lec11-convexity of H` (lines 2410–2416), and notations in `literature/books/Tran2021/appendix-HJ-notions.tex` (lines 23–27, 36–39, 74–92).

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
4. **Mollifier / averaging kernel (`chapter1-HJ.tex`, line 2421):** A fixed $r \in C_c^\infty(\mathbb{R}^n, [0, \infty))$ with $\int_{\mathbb{R}^n} r(x)\,dx = 1$.
5. **Viscous problem and solution (`chapter1-HJ.tex`, lines 2251–2254, 2267–2270, 2422):** For $\varepsilon \in (0, 1)$, $u^\varepsilon$ is the unique smooth solution of $u^\varepsilon(x) + H(x, Du^\varepsilon(x)) = \varepsilon \Delta u^\varepsilon(x)$ in $\mathbb{R}^n$, satisfying the $\varepsilon$-independent Bernstein bound $\|u^\varepsilon\|_{L^\infty(\mathbb{R}^n)} + \|Du^\varepsilon\|_{L^\infty(\mathbb{R}^n)} \le C$.
6. **Adjoint equation (`eq: sig-ep convex`, lines 2431–2439):** For each $y \in \mathbb{R}^n$, $\sigma^\varepsilon \in C^\infty(\mathbb{R}^n, (0, \infty))$ with $\int_{\mathbb{R}^n} \sigma^\varepsilon\,dx = 1$ solves $\sigma^\varepsilon - \operatorname{div}(D_p H(x, Du^\varepsilon)\sigma^\varepsilon) - \varepsilon \Delta \sigma^\varepsilon = r(\cdot + y)$ in $\mathbb{R}^n$.
7. **Conclusion (`chapter1-HJ.tex`, lines 2443–2447):** There exists $C > 0$ independent of $\varepsilon$ (and, by inspection of the proof at lines 2449–2469, also independent of $r$ and $y$) such that
   $$\int_{\mathbb{R}^n} |D^2 u^\varepsilon|^2 \sigma^\varepsilon\,dx \le C\left(1 + \|Dr\|_{L^1(\mathbb{R}^n)}\right),$$
   where $|D^2 u^\varepsilon|^2 = \sum_{i,j=1}^n (u^\varepsilon_{x_i x_j})^2$ (the Frobenius norm squared, summed from $\sum_{i=1}^n |Du^\varepsilon_{x_i}|^2$ in lines 2456–2468).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` | `source` | Dimension of ambient Euclidean space `Eucl n = EuclideanSpace ℝ (Fin n)`. |
| `H : Eucl n → Eucl n → ℝ` | `source` | Hamiltonian $H(x, p)$. |
| `hn : 0 < n` | `standing` | Dimension $n \ge 1$ (`appendix-HJ-notions.tex`, lines 23–27). |
| `hH_smooth : ContDiff ℝ (↑⊤) (hamF H)` | `source` | $H \in C^\infty(\mathbb{R}^n \times \mathbb{R}^n)$ (`chapter1-HJ.tex`, line 2259); `(⊤ : ℕ∞)` coerced to `WithTop ℕ∞` denotes $C^\infty$ rather than analyticity. |
| `hH.contDiff : ContDiff ℝ 3 (hamF H)` (field of `IsBoundedHamiltonian 3 H`) | `source` | Smoothness of order 3, directly implied by `hH_smooth`. |
| `hH.bounded` (field of `IsBoundedHamiltonian 3 H`: `∀ R, ∃ C, ∀ x p, ‖p‖ ≤ R → ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (hamF H) (x, p)‖ ≤ C`) | `ruled (docs/TRAN2021_PLAN.md section 14, owner decision of 30 November 2026; plan.md section 7, restricted statements)` | Orders 0, 1, 2 on slabs follow from `Lec11-coercivity of H` and `Lec11-convexity of H`; order 3 is stronger than the book's $C^2$ slab BUC assumption to replace Schauder estimates as decided on 30 November 2026, matching approved `Bounded-Hamiltonian`, `Static-Vanishing-Viscosity`, and `Static-Viscous-Rate`, and explicitly disclosed in Statement and Fidelity. |
| `hH_dx : ∃ C₁, ∀ x p, ‖fderiv ℝ (fun y => H y p) x‖ ≤ C₁ * (1 + ‖p‖)` | `source` | Linear growth bound on $D_x H$ (`chapter1-HJ.tex`, line 2260); operator norm on `Eucl n` equals the Euclidean norm of $D_x H(x, p)$. |
| `hH_sup : ∀ K, ∃ R, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p` | `source` | Uniform superlinearity (`chapter1-HJ.tex`, line 2261), equivalent to $\lim_{\lVert p\rVert \to \infty} H(x, p)/\lVert p\rVert = \infty$ uniformly in $x$. |
| `θ : ℝ` | `source` | Uniform convexity constant (`chapter1-HJ.tex`, line 2416). |
| `hθ : 0 < θ` | `source` | Strict positivity $\theta > 0$ (`chapter1-HJ.tex`, line 2416). |
| `hH_conv : ∀ x p ξ, θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (H x)) p ξ ξ` | `source` | Uniform convexity $D^2_{pp} H(x, p) \ge \theta I_n$ (`chapter1-HJ.tex`, line 2412). |
| `r : Eucl n → ℝ`, `ContDiff ℝ (↑⊤) r`, `HasCompactSupport r`, `∀ x, 0 ≤ r x`, `∫ x, r x = 1` (in conclusion) | `source` | Smooth compactly supported nonnegative kernel $r \in C_c^\infty(\mathbb{R}^n, [0, \infty))$ of mass 1 (`chapter1-HJ.tex`, line 2421). |
| `ε : ℝ`, `0 < ε` (in conclusion) | `source` | Positive viscosity parameter (`chapter1-HJ.tex`, line 2422). |
| `ε * n ≤ 1` (in conclusion) | `ruled (paper_registry/misprints/Tran2021.md row 30; docs/TRAN2021_PLAN.md section 16, owner decision of 7 December 2026; plan.md section 7, restricted statements)` | Restricts $\varepsilon$ to the Bernstein range $(0, 1/n]$ instead of $(0, 1)$, matching approved `Static-Vanishing-Viscosity` and `Static-Viscous-Rate` and explicitly disclosed in Statement and Fidelity. |
| `w : Eucl n → ℝ`, `ContDiff ℝ 2 w`, `∃ C, ∀ x, abs (w x) ≤ C`, `∃ G, ∀ x, ‖gradient w x‖ ≤ G`, static viscous PDE (in conclusion) | `source` | Bounded $C^2$ solution with bounded gradient solving $w + H(x, Dw) - \varepsilon \Delta w = 0$ (`chapter1-HJ.tex`, lines 2253, 2267–2270, 2422); relaxing smoothness of $w$ from $C^\infty$ to $C^2$ strengthens the implication. |
| `y : Eucl n` (in conclusion) | `source` | Translation point $y \in \mathbb{R}^n$ (`chapter1-HJ.tex`, line 2431). |
| `σ : Eucl n → ℝ`, `ContDiff ℝ 2 σ`, `∀ x, 0 ≤ σ x`, `Integrable σ`, adjoint PDE (in conclusion) | `source` | Nonnegative integrable $C^2$ solution of `eq: sig-ep convex`, $\sigma - \operatorname{div}(D_p H(x, Dw)\sigma) - \varepsilon \Delta \sigma = r(\cdot + y)$ (`chapter1-HJ.tex`, lines 2431–2439); $C^2$, $\sigma \ge 0$, and integrability are strictly weaker than the book's $C^\infty$, $\sigma > 0$, $\int \sigma = 1$. |

## Constant and witness dependence

The constant $C \ge 0$ is quantified before $r, \varepsilon, w, y, \sigma$, so it depends only on $n, H, \theta$ and is independent of $\varepsilon, r, y, w, \sigma$. This matches Tran's proof (`chapter1-HJ.tex`, lines 2449–2469) and is stronger than Tran's literal statement order (`rate of convergence for static problem convex` fixes $r$ before stating Lemma 1.48). Requiring $0 \le C$ rather than $0 < C$ is equivalent because $1 + \int \|Dr\| \ge 1$.

## Source vs. note and note vs. Lean

- **Source vs. note:** The note accurately reproduces all assumptions of Lemma 1.48 (`chapter1-HJ.tex`, lines 2441–2447, together with lines 2257–2264, 2410–2439), explicitly disclosing the two ruled restrictions (`IsBoundedHamiltonian 3 H` and $\varepsilon n \le 1$) and noting that existence of $\sigma$ is not asserted (only quantified over all nonnegative integrable $C^2$ solutions, which is the exact class where $\sigma$ is unique and matches `docs/TRAN2021_PLAN.md` §14 until Stage 6 constructs $\sigma$). Minor editorial observation: Fidelity item 1 cites proof lines `2449–2464` while the proof in `chapter1-HJ.tex` runs through line `2469`; this does not affect the Statement or mathematical fidelity.
- **Note vs. Lean:** The Statement matches `PDEBase.HamiltonJacobi.tran_lemma_1_48` in `Challenges/PDEBase/HamiltonJacobi/StaticViscousAdjoint.lean` quantifier by quantifier and binder by binder:
  - `ContDiff ℝ (↑⊤)` matches $C^\infty$;
  - `IsBoundedHamiltonian 3 H` matches `[[Bounded-Hamiltonian|bounded Hamiltonian of order 3]]`;
  - `‖fderiv ℝ (fun y => H y p) x‖ ≤ C₁ * (1 + ‖p‖)` matches $|D_x H(x, p)| \le C_1(1 + |p|)$;
  - uniform superlinearity and uniform convexity match `hH_sup` and `hH_conv`;
  - the Laplacian trace `∑ i, fderiv ℝ (fderiv ℝ w) x (single i 1) (single i 1)` and `∑ i, ∑ j, (fderiv ℝ (fderiv ℝ w) x (single i 1) (single j 1)) ^ 2` match $\Delta w$ and $|D^2 w|^2$;
  - `Integrable` on `(|D²w|² * σ)` is explicitly asserted in the conjunction alongside the integral bound with $C (1 + \int \|fderiv ℝ r x\|)$.

## Mathematical truth and proof sketch

By `hH_dx` and `hH_sup`, $H$ satisfies `IsCoercivePhi H` (since $\frac{1}{2}H(x,p)^2 + D_x H(x,p)\cdot p \ge \frac{1}{2}K^2 \|p\|^2 - C_1(1+\|p\|)\|p\| \to \infty$ as $\|p\| \to \infty$). Together with `hH`, `tran_corollary_1_28` yields uniqueness of the bounded $C^2$ solution $w$ (with bounded gradient) and $\varepsilon$-independent bounds $|w(x)| \le M_0$ and $\|Dw(x)\| \le R_0$ for $0 < \varepsilon$ and $\varepsilon n \le 1$.

For fixed $\varepsilon > 0$, interior elliptic $W^{2,p}$ regularity, Morrey embedding, and Schauder estimates applied to the equation $\varepsilon \Delta w = w + H(x, Dw)$ with `IsBoundedHamiltonian 3 H` boost $w$ to $C^{4,\alpha}_b(\mathbb{R}^n)$, so $w, Dw, D^2 w, D^3 w, D^4 w$ are bounded on $\mathbb{R}^n$ and $b(x) := D_p H(x, Dw(x)) \in C^3_b(\mathbb{R}^n)$.

Differentiating $w + H(x, Dw) - \varepsilon \Delta w = 0$ twice along coordinate $e_i$ gives
$$\mathcal{L}^\varepsilon[w_{x_i x_i}] + H_{x_i x_i} + 2 \sum_k H_{x_i p_k} w_{x_i x_k} + \sum_{k,l} H_{p_k p_l} w_{x_i x_k} w_{x_i x_l} = 0.$$
Using `hH_conv` ($\sum_{k,l} H_{p_k p_l} w_{x_i x_k} w_{x_i x_l} \ge \theta \|Dw_{x_i}\|^2$), the $R_0$-slab bound on $D^2 \hat H$ from `IsBoundedHamiltonian 3 H`, and Young's inequality on $2 H_{x_i p_k} w_{x_i x_k}$, we obtain
$$\mathcal{L}^\varepsilon[w_{x_i x_i}] + \frac{\theta}{2} \|Dw_{x_i}\|^2 \le C_0$$
for a constant $C_0$ depending only on $n, H, \theta$ (and independent of $\varepsilon, r, y, \sigma$).

Take a smooth radial cutoff $\chi \in C_c^\infty(\mathbb{R}^n, [0, 1])$ with $\chi = 1$ on $B(0, 1)$, $\chi = 0$ outside $B(0, 2)$, and define $\chi_R(x) = \chi(x/R)$. Pairing $\chi_R$ with the adjoint equation for $\sigma$ and integrating by parts gives
$$\int \sigma \mathcal{L}^\varepsilon[\chi_R]\,dx = \int r(x + y) \chi_R(x)\,dx.$$
Since $\|D\chi_R\|_\infty = O(1/R)$, $\|D^2 \chi_R\|_\infty = O(1/R^2)$, $b$ is bounded, and $\sigma \in L^1(\mathbb{R}^n)$ with $\sigma \ge 0$, dominated convergence as $R \to \infty$ gives $\int_{\mathbb{R}^n} \sigma\,dx = \int_{\mathbb{R}^n} r(x + y)\,dx = 1$.

Next, multiply $\mathcal{L}^\varepsilon[w_{x_i x_i}] + \frac{\theta}{2}\|Dw_{x_i}\|^2 \le C_0$ by the nonnegative function $\chi_R \sigma$ and integrate over $\mathbb{R}^n$. Using the adjoint equation in the form $\int \mathcal{L}^\varepsilon[\varphi] \sigma = \int r(\cdot + y)\varphi$ for $\varphi = \chi_R w_{x_i x_i} \in C_c^2$, together with the boundedness of $w_{x_i x_i}$, $Dw_{x_i x_i}$, and $b$, the cutoff error terms involving $D\chi_R$ and $\Delta\chi_R$ vanish at rate $O(1/R)\|\sigma\|_{L^1} \to 0$ as $R \to \infty$, while
$$\int r(x+y) \chi_R(x) w_{x_i x_i}(x)\,dx = -\int \bigl(r_{x_i}(x+y) \chi_R(x) + r(x+y) (\chi_R)_{x_i}(x)\bigr) w_{x_i}(x)\,dx \to -\int r_{x_i}(x+y) w_{x_i}(x)\,dx.$$
Since $|w_{x_i}| \le R_0$, the limit is bounded by $R_0 \int |r_{x_i}(x+y)|\,dx \le R_0 \int \|Dr(x)\|\,dx$. Passing $R \to \infty$ via Fatou's lemma yields $\int_{\mathbb{R}^n} \|Dw_{x_i}\|^2 \sigma\,dx \le \frac{2}{\theta}(C_0 + R_0 \int \|Dr\|)$ (and integrability). Summing over $i \in \mathrm{Fin}\,n$ yields integrability and the bound for $|D^2 w|^2 \sigma$ with $C$ independent of $\varepsilon, r, y, \sigma$.

## Vacuity, junk values, readability, and mechanical warnings

- **Vacuity:** Non-vacuous. Take $H(x, p) = \frac{1}{2}\|p\|^2$ (satisfying all hypotheses with $\theta = 1$), $w = 0$, any valid kernel $r$ and point $y \in \mathbb{R}^n$, and $\sigma = K_\varepsilon * r(\cdot + y)$, where $K_\varepsilon$ is the Bessel/resolvent kernel of $1 - \varepsilon\Delta$ on $\mathbb{R}^n$; then $\sigma \in C^\infty(\mathbb{R}^n, (0, \infty)) \cap L^1(\mathbb{R}^n)$ solves $\sigma - \varepsilon \Delta \sigma = r(\cdot + y)$ and $|D^2 w|^2 \sigma = 0$.
- **Junk values:** `w` and `σ` are $C^2$, `H` is $C^\infty$, and `r` is $C_c^\infty$, so every `fderiv`, `gradient`, `iteratedFDeriv`, and integral in the hypotheses is genuine. The composition $z \mapsto \sigma(z)\,(D_p H(z, Dw(z)))_i$ is $C^1$ since $w \in C^2$, $\sigma \in C^2$, and $H \in C^\infty$. Integrability of $|D^2 w|^2 \sigma$ is explicitly proved in the conclusion rather than left as an unguarded integral.
- **Readability:** Standard PDE formulation in `EuclideanSpace ℝ (Fin n)`.
- **Mechanical warnings:** `mfg.py coherence` ran cleanly with `1400 notes, 0 problems` and no warnings.

Verdict: PASS
