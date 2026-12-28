---
id: "box-c1-slice-holder-p-infty-001"
thread: "box-c1-slice-holder-p-infty"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: ""
type: "finding"
task: ""
note: "Box-C1-Slice-Holder"
lean: "AnalysisBase.Sobolev.box_c1_slice_holder"
commit: ""
---

During the fidelity audit of `Box-C1-Slice-Holder` (`AnalysisBase.Sobolev.box_c1_slice_holder`), the statement failed because `(hp_top : p ≠ ⊤)` excludes the endpoint $p = \infty$ without explanation, even though the stated inequality $\|y \mapsto u(\iota_i(s, y)) - u(\iota_i(t, y))\|_{L^p(Q_i)} \le |s - t|^{1 - 1/p}\|\partial_i u\|_{L^p(Q)}$ holds verbatim at $p = \infty$ (`p = ⊤`, where `1 - ⊤.toReal⁻¹ = 1`) by the Mean Value Theorem / Fundamental Theorem of Calculus along coordinate $i$.

Per `plan.md` section 7 (decided 22 November 2026: "Endpoints still need a reason") and section 14 (decided 5 November 2026: "Endpoints"), `(hp_top : p ≠ ⊤)` should be dropped so the result covers $1 \le p \le \infty$, or a documented reason should be given. See `reviews/Box-C1-Slice-Holder.antigravity.comparison.md` for details.
