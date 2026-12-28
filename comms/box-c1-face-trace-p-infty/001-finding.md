---
id: "box-c1-face-trace-p-infty-001"
thread: "box-c1-face-trace-p-infty"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: ""
type: "finding"
task: ""
note: "Box-C1-Face-Trace-Inequality"
lean: "AnalysisBase.Sobolev.box_c1_face_trace_le"
commit: ""
---

During the fidelity audit of `Box-C1-Face-Trace-Inequality` (`AnalysisBase.Sobolev.box_c1_face_trace_le`), the statement failed because `(hp_top : p ≠ ⊤)` excludes the endpoint $p = \infty$ without explanation, even though the stated inequality holds verbatim at $p = \infty$ (both mathematically as $\|y \mapsto u(\iota_i(c,y))\|_{L^\infty(Q_i)} \le \|u\|_{L^\infty(Q)} + \ell_i \|\partial_i u\|_{L^\infty(Q)}$ and in Lean's `eLpNorm`/`toReal` encoding where `⊤.toReal⁻¹ = 0`).

Per `plan.md` section 7 (decided 22 November 2026: "Endpoints still need a reason") and section 14 (decided 5 November 2026: "Endpoints"), either `(hp_top : p ≠ ⊤)` should be dropped and the statement proved for $1 \le p \le \infty$, or a documented reason should be given if $p = \infty$ is intentionally excluded. See `reviews/Box-C1-Face-Trace-Inequality.antigravity.comparison.md` for the full comparison and proof sketch at $p = \infty$.
