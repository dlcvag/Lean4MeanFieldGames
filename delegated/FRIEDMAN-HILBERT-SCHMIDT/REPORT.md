# Report: FRIEDMAN-HILBERT-SCHMIDT

## 1. What Was Stated and Proved

All requested results from Avner Friedman, *Foundations of Modern Analysis* (`friedmanFoundationsModernAnalysis1982`, Problem 4.4.9 on p. 138, Problem 5.1.4 on p. 188, and Section 6.9, Theorem 6.9.1 on pp. 237–239) were stated in `docs/proposals/FRIEDMAN-HILBERT-SCHMIDT.md` and proved in full (with zero `sorry` and no extra axioms) over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`):

### `lean/AnalysisBase/FunctionalAnalysis/HilbertSchmidtKernel.lean` (608 lines)
- `hilbertSchmidtOperator`: constructs the continuous linear integral operator $T : L^2(Y, \nu; \mathbb{K}) \to L^2(X, \mu; \mathbb{K})$ associated with a square-integrable kernel $K \in L^2(\mu \times \nu)$ on a product of $\sigma$-finite measure spaces $(X, \mu)$ and $(Y, \nu)$ (Problem 4.4.9, p. 138; eq. (6.9.1), p. 237).
- `hilbertSchmidtOperator_integrable_ae`: proves explicit $\mu$-almost-everywhere $\nu$-integrability of $y \mapsto K(x, y) f(y)$ for every $f \in L^2(\nu)$, ensuring the integral formula is non-vacuous.
- `hilbertSchmidtOperator_coeFn_ae`: proves $(Tf)(x) = \int_Y K(x, y) f(y) \, d\nu(y)$ for $\mu$-almost every $x \in X$.
- `norm_hilbertSchmidtOperator_le`: proves $\|T\| \le \|K\|_{L^2(\mu \times \nu)}$ (Problem 4.4.9, p. 138).
- `hilbertSchmidtOperator_summable_norm_sq` and `hilbertSchmidtOperator_isCompactOperator`: proves $\sum_{i \in \iota} \|T(b_i)\|^2 < \infty$ for every Hilbert basis $b$ of $L^2(\nu)$ and `IsCompactOperator T` (Problem 5.1.4, p. 188; Section 6.9, p. 238).
- `memLp_conj_swap`, `adjoint_hilbertSchmidtOperator`, and `hilbertSchmidtOperator_isSelfAdjoint_iff`: proves that the Hilbert-space adjoint $T^\dagger$ is the integral operator with conjugate-transposed kernel $(y, x) \mapsto \overline{K(x, y)}$, and that on $(X, \mu) = (Y, \nu)$ the operator $T$ is self-adjoint if and only if $K(x, y) = \overline{K(y, x)}$ for $(\mu \times \mu)$-almost every $(x, y)$ (Section 6.9, p. 238; the converse direction uses a $\pi$-$\lambda$ induction on finite-measure spanning rectangles to show $L^2$ kernels determine their operators uniquely up to a.e. equality).

### `lean/AnalysisBase/FunctionalAnalysis/HilbertSchmidtExpansion.lean` (952 lines)
- `hilbertSchmidt_expansion_of_hilbertBasis`: given *any* Hilbert basis $b$ of $L^2(X, \mu; \mathbb{K})$ of eigenvectors of $A = \operatorname{hilbertSchmidtOperator}(\mu, \mu, K)$ with real eigenvalues $\mu_{\mathrm{eig}}$ and any pointwise integral eigenfunctions $\varphi_i$ on $\{i : \mu_{\mathrm{eig}}(i) \neq 0\}$ representing $b_i$ and satisfying $\int_X K(x, y) \varphi_i(y) \, d\mu(y) = \mu_{\mathrm{eig}}(i) \varphi_i(x)$ everywhere on $X$, proves that for every $g \in L^2(\mu)$ with $f = Ag$ and $c_i = \langle b_i, f \rangle_{\mathbb{K}}$ (Friedman's $(f, \varphi_i)$), $\sum_i \|c_i \varphi_i(x)\|$ is summable at every $x \in X$ and converges uniformly on $X$ (eq. (6.9.4)), $\sum_i c_i \varphi_i(x)$ converges uniformly on $X$, $\sum_i c_i b_i = f$ in $L^2(\mu)$, $y \mapsto K(x, y) g(y)$ is $\mu$-integrable for all $x \in X$, and $x \mapsto \sum_i c_i \varphi_i(x)$ agrees $\mu$-almost everywhere with $f$ and with $x \mapsto \int_X K(x, y) g(y) \, d\mu(y)$.
- `hilbertSchmidt_expansion` (**Friedman Theorem 6.9.1, p. 238**): constructs the sequence of orthonormal eigenfunctions $(\varphi_m)_{m \in S}$ with non-zero real eigenvalues $(\lambda_m)_{m \in S}$ indexed by $S = \{0, \dots, N - 1\}$ (finite rank) or $S = \mathbb{N}$ (infinite rank), ordered with $|\lambda_m| \ge |\lambda_n|$ for $m \le n$, satisfying the pointwise integral eigenvalue equation everywhere on $X$, and establishes the full uniform, absolute, $L^2$, and $\mu$-a.e. expansion of $f = Ag$. (No separability hypothesis on $L^2(X, \mu)$ is needed: summability of $\sum_i \mu_{\mathrm{eig}}(i)^2$ automatically implies countability and finite superlevel sets of the non-zero eigenvalues.)
- `hilbertSchmidt_expansion_continuous`: for a continuous Hermitian-symmetric kernel $K : X \times X \to \mathbb{K}$ on a compact second-countable topological space $X$ with a finite `IsOpenPosMeasure` $\mu$, proves continuity of $\varphi_m$ and **everywhere** pointwise equality $\sum_{m \in S} c_m \varphi_m(x) = \int_X K(x, y) g(y) \, d\mu(y)$ for all $x \in X$ (covering continuous Green's functions as in Friedman Theorem 6.9.2, p. 241).

---

## 2. What Mathlib and `lean/` Already Had

- **Mathlib**:
  - `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot` (`Mathlib/Analysis/InnerProductSpace/Spectrum.lean`): triviality of the joint orthogonal complement of the eigenspaces of a compact symmetric operator over `[RCLike 𝕜]`.
  - `IsCompactOperator`, `isCompactOperator_of_tendsto`, `isCompactOperator_of_locallyCompactSpace_dom` (`Mathlib/Analysis/Normed/Operator/Compact/Basic.lean`).
  - `L2.inner_def`, `L2.integrable_inner`, `memLp_two_iff_integrable_sq_norm`, `indicatorConstLp`, and Fubini–Tonelli (`integral_prod`, `integral_prod_symm`, `Measure.measurePreserving_swap`).
  - Mathlib had **no** Hilbert–Schmidt integral operator construction, adjoint/self-adjointness characterization, or Hilbert–Schmidt eigenfunction expansion theorem.
- **Project library (`lean/`)**:
  - `SpectralCompact.lean` had `hilbertSchmidt_integralOperator_isCompactOperator`, an existential (`∃ T, ...`) compactness statement restricted to a **single** measure space $(\Omega, \mu)$ over `ℝ`, without explicit section integrability, without a named operator definition, without adjoint/self-adjointness, and without the Hilbert–Schmidt expansion theorem.
  - `CompactNormal.lean` and `CompactSelfAdjointComplex.lean` had eigenbasis existence over `ℂ`, and `SpectralCompact.lean` had it over `ℝ` under `[SeparableSpace H]`. In `HilbertSchmidtExpansion.lean` we proved the unified `[RCLike 𝕜]` helper `exists_hilbertBasis_eigenvectors_rclike` without separability.

---

## 3. Mathematical Finding on Representatives and Null Sets in Theorem 6.9.1

When formalizing Friedman's Theorem 6.9.1 (pp. 238–239), two representation points require care:

1. **Canonical integral representatives of eigenfunctions**: $L^2(\mu)$ eigenvectors are equivalence classes modulo $\mu$-null sets; modifying a representative at even one point destroys uniform convergence. Friedman's proof (eqs. (6.9.5)–(6.9.6), p. 239) uses the canonical integral representatives $\varphi_m(x) = \lambda_m^{-1} \int_X K(x, y) e_m(y) \, d\mu(y)$, which satisfy $\int_X K(x, y) \varphi_m(y) \, d\mu(y) = \lambda_m \varphi_m(x)$ at *every* $x \in X$.
2. **Counterexample to naive everywhere equality with $\int K(x, y) g(y) \, d\mu(y)$ under purely measurable hypotheses**: In Friedman's statement, $f \in L^2(\Omega)$ is an $L^2$ class $f = Ag$. If one instead demanded $\sum_m c_m \varphi_m(x) = \int_\Omega K(x, y) g(y) \, dy$ at *every* $x \in \Omega$ (with no null-set exception) under Friedman's purely measurable assumptions, the claim is false:
   - Take $\Omega = (0, 1)$ with Lebesgue measure, $g \equiv 1$, and $K(x, y) = 1$ if $(x = 1/2 \wedge y \neq 1/2)$ or $(y = 1/2 \wedge x \neq 1/2)$ and $0$ otherwise.
   - Then $K$ is Borel measurable on $\Omega \times \Omega$, $K(x, y) = K(y, x)$ holds *everywhere* on $\Omega \times \Omega$, $\iint_{\Omega \times \Omega} |K|^2 = 0 < \infty$, and $\sup_{x \in \Omega} \int_\Omega |K(x, y)|^2 \, dy = 1 < \infty$.
   - Since $K = 0$ a.e. on $\Omega \times \Omega$, $A = 0$ on $L^2(\Omega)$, so $S = \emptyset$ and $\sum_{m \in S} c_m \varphi_m(x) = 0$ everywhere, whereas $\int_0^1 K(1/2, y) g(y) \, dy = 1$ at $x = 1/2$.
   - What Friedman's proof establishes (and `hilbertSchmidt_expansion` states) is that $\sum_{m \in S} c_m \varphi_m(x)$ converges uniformly and absolutely on *all* of $X$ to a bounded function representing $f = Ag$ in $L^2(\mu)$ (agreeing $\mu$-almost everywhere with $f$ and with $x \mapsto \int_X K(x, y) g(y) \, d\mu(y)$). Under continuity of $K$ and `[μ.IsOpenPosMeasure]`, both sides are continuous and therefore equal *at every point* $x \in X$ (`hilbertSchmidt_expansion_continuous`).

---

## 4. What Is Left Out

Nothing was left out. Every result in the task description is stated and proved without `sorry`.

---

## 5. New Public Definitions Needing Owner Approval

- `AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator` (in `lean/AnalysisBase/FunctionalAnalysis/HilbertSchmidtKernel.lean`): the continuous linear integral operator `Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ` induced by a kernel `K : X × Y → 𝕜` satisfying `MemLp K 2 (μ.prod ν)` on $\sigma$-finite measure spaces.

No definitions were added in `HilbertSchmidtExpansion.lean` or under `Spec/`.

---

## 6. Points of Uncertainty / Design Choices for Review

- **Choice of headline expansion statement**: We provided three complementary public theorems in `HilbertSchmidtExpansion.lean`:
  1. `hilbertSchmidt_expansion` (self-contained Theorem 6.9.1 with ordered non-zero eigenvalues $|\lambda_m| \ge |\lambda_n|$ on $S = \{0, \dots, N-1\}$ or $S = \mathbb{N}$),
  2. `hilbertSchmidt_expansion_of_hilbertBasis` (applicable to any externally supplied Hilbert basis of eigenvectors of $A$, such as boundary-value eigenfunctions in Theorem 6.9.2), and
  3. `hilbertSchmidt_expansion_continuous` (everywhere pointwise equality for continuous kernels on compact spaces).
  When creating vault notes and challenges, the owner can keep `hilbertSchmidt_expansion` as the main note for Theorem 6.9.1 and decide whether the other two should have separate notes or remain supporting library theorems.

---

## 7. Verification Run

All required verification commands passed in `~/WorkLocal/lean4mfg/delegated/FRIEDMAN-HILBERT-SCHMIDT`:
- `lake build AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel AnalysisBase.FunctionalAnalysis.HilbertSchmidtExpansion check_axioms`: passed (0 errors, 0 style/linter warnings).
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel AnalysisBase.FunctionalAnalysis.HilbertSchmidtExpansion`: `check_axioms: OK (53 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (6891 declarations in 274 modules)`, `check_axioms: OK (6891 declarations)`, `coherence: 430 notes, 0 problems`).
