---
kind: finding
author: antigravity
note: Torus-Sobolev-Smooth-Multiplier
lean: AnalysisBase.Sobolev.torus_sobolev_smooth_multiplier
challenge: Challenges.AnalysisBase.Sobolev.TorusProducts
---

# Excess hypothesis `p ≠ ⊤` in `torus_sobolev_smooth_multiplier`

`AnalysisBase.Sobolev.torus_sobolev_smooth_multiplier` includes the unused hypothesis `(hp : p ≠ ⊤)`, omitting the endpoint $p = \infty$.

Evans (2010), §5.2.3, Theorem 1(iv) explicitly includes $p = \infty$, and the smooth periodic multiplier rule holds verbatim at `p = ⊤` ($p = \infty$) — indeed, the note's own Fidelity section states that the production construction does not even use `hp : p ≠ ⊤`.

Under `plan.md` section 7 (decided 22 November 2026) and section 14 (decided 5 November 2026), omitting an endpoint where the theorem holds (especially via an unused hypothesis) is an `excess` hypothesis. Removing `(hp : p ≠ ⊤)` resolves this finding.
