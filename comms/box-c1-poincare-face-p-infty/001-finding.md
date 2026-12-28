---
id: "box-c1-poincare-face-p-infty-001"
thread: "box-c1-poincare-face-p-infty"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: ""
type: "finding"
task: ""
note: "Box-C1-Poincare-Face"
lean: "AnalysisBase.Sobolev.box_c1_poincare_face"
commit: ""
---

During the fidelity audit of `Box-C1-Poincare-Face` (`AnalysisBase.Sobolev.box_c1_poincare_face`), the statement failed because `(hp_top : p ≠ ⊤)` excludes the endpoint $p = \infty$ without explanation, even though the stated inequality $\|u\|_{L^p(Q)} \le (b_i - a_i)\|\partial_i u\|_{L^p(Q)}$ holds verbatim at $p = \infty$ (`p = ⊤`) by the Fundamental Theorem of Calculus along coordinate $i$.

Per `plan.md` section 7 (decided 22 November 2026: "Endpoints still need a reason") and section 14 (decided 5 November 2026: "Endpoints"), `(hp_top : p ≠ ⊤)` should be dropped so the result covers $1 \le p \le \infty$, or a documented reason should be given. See `reviews/Box-C1-Poincare-Face.antigravity.comparison.md` for details.
