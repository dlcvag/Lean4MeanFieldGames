---
kind: finding
author: antigravity
note: Torus-Sobolev-Iff-Translation-Lipschitz
lean: AnalysisBase.Sobolev.torus_sobolev_iff_translation_lipschitz
challenge: Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients
---

# Excess hypothesis `p ≠ ⊤` in `torus_sobolev_iff_translation_lipschitz`

`AnalysisBase.Sobolev.torus_sobolev_iff_translation_lipschitz` includes the hypothesis `(hp_top : p ≠ ⊤)`, omitting the endpoint $p = \infty$.

Brezis (2011), Proposition 9.3 `(i) ⇔ (iii)` explicitly includes $p = \infty$, and both directions of the formal equivalence hold verbatim at `p = ⊤` ($p = \infty$) on the torus: the forward direction is already proved as `norm_torusTranslate_value_sub_le_top` (in `TorusLipschitz.lean`), and the reverse direction holds by weak-$*$ sequential compactness in $L^\infty(\mathbb{T}^d) \cong (L^1(\mathbb{T}^d))^*$ (using $h = h_n e_i$ with $h_n = 1/(n+1)$ and testing against smooth periodic functions).

Under `plan.md` section 7 (decided 22 November 2026) and section 14 (decided 5 November 2026), omitting an endpoint where the theorem holds (without a counterexample or a separate formal $p = \infty$ result) is an `excess` hypothesis. Removing `(hp_top : p ≠ ⊤)` resolves this finding.
