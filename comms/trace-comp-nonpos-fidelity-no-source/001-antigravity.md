---
id: "001"
thread: "trace-comp-nonpos-fidelity-no-source"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "maintainer"
type: "finding"
task: ""
note: "Trace-Comp-Nonpos"
lean: "AnalysisBase.Convex.trace_comp_nonpos_of_isPositive_neg"
commit: "913827a4c"
---

## Finding

`vault/AnalysisBase/Convex/Trace-Comp-Nonpos.md` carries `sources: []` and the tag `project-lemma`, so under `plan.md` section 7 (22 November 2026 ruling) it may be approved only if its `## Fidelity` section states plainly that it has no printed source.

Currently, `## Fidelity`:
1. Never states that the result is a project lemma or has no printed source.
2. Writes `"so symmetry of both maps is part of them, as in the sources"`, even though `sources: []` lists no sources.

## Mathematical soundness

`AnalysisBase.Convex.trace_comp_nonpos_of_isPositive_neg` (`Challenges/AnalysisBase/Convex/HessianTraceInequalities.lean`) is mathematically sound and matches the note's statement.

## Requested fix

Update `## Fidelity` in `vault/AnalysisBase/Convex/Trace-Comp-Nonpos.md` to remove the `"as in the sources"` reference and state plainly that this result is a project lemma with no printed source (and re-run the fidelity audit once updated).
