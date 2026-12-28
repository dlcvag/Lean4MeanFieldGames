---
id: "box-c1-poincare-wirtinger-p-infty-001"
thread: "box-c1-poincare-wirtinger-p-infty"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: ""
note: "Box-C1-Poincare-Wirtinger"
lean: "AnalysisBase.Sobolev.box_c1_poincare_wirtinger"
commit: ""
---

`AnalysisBase.Sobolev.box_c1_poincare_wirtinger` includes the excess hypothesis `(hp_top : p ≠ ⊤)`, omitting the endpoint $p = \infty$ even though:

1. The cited source (Evans 2010, §5.8.1, Theorem 1, p. 290) holds for all $1 \le p \le \infty$.
2. The exact inequality with the same constant $2^n \sum_{j=1}^n (b_j - a_j)$ holds at $p = \infty$: for any $x, y \in Q = \prod_{j=1}^n [a_j, b_j]$, telescoping along coordinate segments gives $|u(x) - u(y)| \le \sum_{i=1}^n (b_i - a_i) \|\partial_i u\|_{L^\infty(Q)}$, and averaging over $y \in Q$ (for $V > 0$) yields $\|u - \bar{u}\|_{L^\infty(Q)} \le \bigl(\sum_j (b_j - a_j)\bigr) \sum_i \|\partial_i u\|_{L^\infty(Q)} \le 2^n \bigl(\sum_j (b_j - a_j)\bigr) \sum_i \|\partial_i u\|_{L^\infty(Q)}$ (with $V = 0$ and $n = 0$ giving $0 \le \text{RHS}$).
3. Under `plan.md` section 7 ("Endpoints still need a reason", decided 22 November 2026) and section 14 ("Endpoints", decided 5 November 2026), omitting $p = \infty$ where the result holds without a counterexample or separate endpoint result is not covered by the restricted-statement ruling.

Recommendation: drop `(hp_top : p ≠ ⊤)` from `box_c1_poincare_wirtinger` and prove the $p = \infty$ case (or add a separate $p = \infty$ result and cite it in the note).
