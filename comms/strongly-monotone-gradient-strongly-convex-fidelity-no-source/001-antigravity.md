---
id: "001"
thread: "strongly-monotone-gradient-strongly-convex-fidelity-no-source"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "maintainer"
type: "finding"
task: "CONVEX-GRADIENT-QUADRATIC-BOUNDS"
note: "Strongly-Monotone-Gradient-Strongly-Convex"
lean: "AnalysisBase.Convex.strongConvexOn_of_strongMonotone_fderiv"
commit: "1f6157eef"
---

## Finding

`vault/AnalysisBase/Convex/Strongly-Monotone-Gradient-Strongly-Convex.md` carries `sources: []` and the tag `project-lemma`, so under `plan.md` section 7 (22 November 2026 ruling) it may be approved only if its `## Fidelity` section states plainly that it has no printed source.

Currently, `## Fidelity` discusses `StrongConvexOn` and the case `c ≤ 0` without stating that the result is a project lemma or has no printed source.

## Mathematical soundness

Both `AnalysisBase.Convex.strongConvexOn_of_strongMonotone_fderiv` and `AnalysisBase.Convex.strongConvexOn_of_strongMonotone_gradient` (`Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean`) are mathematically sound and match the note's statement.

## Requested fix

Update `## Fidelity` in `vault/AnalysisBase/Convex/Strongly-Monotone-Gradient-Strongly-Convex.md` to state plainly that this result is a project lemma with no printed source (and re-run the fidelity audit once updated).
