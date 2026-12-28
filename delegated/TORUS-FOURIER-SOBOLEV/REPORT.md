# Report: TORUS-FOURIER-SOBOLEV

## Summary

Completed `TORUS-FOURIER-SOBOLEV` on branch `work/TORUS-FOURIER-SOBOLEV`:

1. **`lean/AnalysisBase/Sobolev/TorusFourier.lean`** (565 lines, 0 `sorry`, standard axioms only):
   - `AnalysisBase.Sobolev.torus_mFourierCoeff_gradient` (`Torus-Fourier-Coefficient-Weak-Derivative`):
     For $u \in W^{1,p}(\mathbb{T}^d)$ ($1 \le p \le \infty$), $i \in \mathrm{Fin}\,d$, and $k \in \mathbb{Z}^d$,
     $$\widehat{\partial_i u}(k) = 2\pi i k_i \hat{u}(k),$$
     proved by constructing explicit smooth periodic cosine and sine test functions $\varphi_c(x) = \cos(2\pi n \cdot x)$ and $\varphi_s(x) = \sin(2\pi n \cdot x)$ on $\mathbb{T}^d$, computing their Fréchet derivatives, and applying `HasWeakDeriv.integral_eq` with $n = -k$.
   - `AnalysisBase.Sobolev.torus_gradient_parseval` (`Torus-Gradient-Parseval`):
     For $u \in W^{1,2}(\mathbb{T}^d)$,
     $$\sum_{i=1}^d \|\partial_i u\|_{L^2(\mathbb{T}^d)}^2 = 4\pi^2 \sum_{k \in \mathbb{Z}^d} \left(\sum_{i=1}^d k_i^2\right) \|\hat{u}(k)\|^2,$$
     proved by lifting real $L^2(\mathbb{T}^d)$ functions isometrically into $L^2(\mathbb{T}^d; \mathbb{C})$ via `Complex.ofRealLI.compLpL`, applying `UnitAddTorus.hasSum_sq_mFourierCoeff` to each $\partial_i u$, substituting `torus_mFourierCoeff_gradient`, and summing over $i \in \mathrm{Fin}\,d$.
   - `AnalysisBase.Sobolev.torus_h1_fourier_characterization` (`Torus-H1-Fourier-Characterization`):
     For $u \in L^2(\mathbb{T}^d)$, $(\exists v \in W^{1,2}(\mathbb{T}^d),\; \mathrm{value}\,v = u) \iff \mathrm{Summable}\,(k \mapsto (\sum_i k_i^2) \|\hat{u}(k)\|^2)$.
     The reverse direction constructs the candidate weak gradient in $L^2(\mathbb{T}^d; \mathbb{C})$ via `UnitAddTorus.mFourierBasis.repr.symm`, projects to real $L^2(\mathbb{T}^d)$ via `Complex.reCLM.compLp`, and verifies integration by parts against every smooth periodic test function $\varphi$ via `UnitAddTorus.hasSum_prod_mFourierCoeff` and `torus_mFourierCoeff_gradient` applied to `Torus.ofSmooth 2 φ`.
   - `AnalysisBase.Sobolev.torus_poincare_sharp_l2` (`Torus-Poincare-Sharp-L2`):
     For $u \in W^{1,2}(\mathbb{T}^d)$,
     $$\left\|u - \bar{u}\right\|_{L^2(\mathbb{T}^d)} \le (2\pi)^{-1} \sqrt{\sum_{i=1}^d \|\partial_i u\|_{L^2(\mathbb{T}^d)}^2},$$
     where $\bar{u} = \int_{\mathbb{T}^d} u \, d\mu$, proved by showing $\widehat{u - \bar{u}}(0) = 0$ and $\widehat{u - \bar{u}}(k) = \hat{u}(k)$ for $k \neq 0$, bounding $1 \le \sum_i k_i^2$ for $k \neq 0$, and combining Parseval's identity with `torus_gradient_parseval`.

2. **`docs/proposals/TORUS-FOURIER-SOBOLEV.md`**:
   - Proposes the four vault notes (`Torus-Fourier-Coefficient-Weak-Derivative`, `Torus-H1-Fourier-Characterization`, `Torus-Gradient-Parseval`, `Torus-Poincare-Sharp-L2`) with verbatim theorem signatures, imports (`import Mathlib` and `import AnalysisBase.Spec.Sobolev.Torus`), `Evans2010` citations (§5.8.5, Theorem 8, printed p. 297, proof on p. 298), non-vacuity checks, and dependency notes.

## Verification

- `lake build AnalysisBase.Sobolev.TorusFourier check_axioms` succeeded with 0 warnings/errors.
- `lake exe check_axioms AnalysisBase.Sobolev.TorusFourier` passed (`OK`).
- `python3 tools/mfg.py check` passed all gates.
