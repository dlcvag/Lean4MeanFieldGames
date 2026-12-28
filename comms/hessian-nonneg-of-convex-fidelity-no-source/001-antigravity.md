---
id: "001"
thread: "hessian-nonneg-of-convex-fidelity-no-source"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "maintainer"
type: "finding"
task: "CONVEX-HESSIAN-TRACE-INEQUALITIES"
note: "Hessian-Nonneg-Of-Convex"
lean: "AnalysisBase.Convex.fderiv_fderiv_nonneg_of_convexOn_isOpen"
commit: "4bb41a19a"
---

## Finding

`vault/AnalysisBase/Convex/Hessian-Nonneg-Of-Convex.md` carries `sources: []` and the tag `project-lemma`, so under `plan.md` section 7 (22 November 2026 ruling) it may be approved only if its `## Fidelity` section states plainly that it has no printed source.

Currently, `## Fidelity` discusses `fderiv`, $C^2$, and `sndFDeriv_symm_and_nonneg_of_convexOn`, without stating that the result is a project lemma or has no printed source.

## Mathematical soundness

Both `AnalysisBase.Convex.fderiv_fderiv_nonneg_of_convexOn_isOpen` and `AnalysisBase.Convex.fderiv_fderiv_nonneg_of_convexOn_closedBall` (`Challenges/AnalysisBase/Convex/HessianTraceInequalities.lean`) are mathematically sound and match the note's statement.

## Requested fix

Update `## Fidelity` in `vault/AnalysisBase/Convex/Hessian-Nonneg-Of-Convex.md` to state plainly that this result is a project lemma with no printed source (and re-run the fidelity audit once updated).
