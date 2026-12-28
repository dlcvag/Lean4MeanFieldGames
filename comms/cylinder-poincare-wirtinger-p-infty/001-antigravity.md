---
id: "cylinder-poincare-wirtinger-p-infty-001"
thread: "cylinder-poincare-wirtinger-p-infty"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: ""
note: "Cylinder-Poincare-Wirtinger"
lean: "AnalysisBase.Sobolev.cylinder_poincare_wirtinger"
commit: ""
---

`AnalysisBase.Sobolev.cylinder_poincare_wirtinger` includes the excess hypothesis `(hp_top : p ≠ ⊤)`, omitting the endpoint $p = \infty$ even though:

1. Both cited sources (Evans 2010, §5.8.1 Theorem 1, p. 290; Brezis 2011, Comments on Ch. 9, pp. 312–313) cover $p = \infty$.
2. The exact inequality with the same constant $(d + 1)$ holds at $p = \infty$ (e.g., since $\mu_{d,T}$ has finite measure $T$, passing to the limit $p \to \infty$ in the finite-$p$ inequality yields $\|f - \bar{f}\|_{L^\infty(\mu_{d,T})} \le (d+1)(T\|g_t\|_{L^\infty(\mu_{d,T})} + \sum_i \|g_i\|_{L^\infty(\mu_{d,T})})$).
3. Under `plan.md` section 7 ("Endpoints still need a reason", decided 22 November 2026) and section 14 ("Endpoints", decided 5 November 2026), omitting $p = \infty$ where the result holds without a counterexample or separate endpoint result is not covered by the restricted-statement ruling.

Recommendation: drop `(hp_top : p ≠ ⊤)` from `cylinder_poincare_wirtinger` and prove the $p = \infty$ case (e.g. by taking $p \to \infty$ on the finite-measure cylinder, or add a separate $p = \infty$ result and cite it in the note).
