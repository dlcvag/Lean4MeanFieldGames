---
id: "box-rellich-subsequence-p-infty-001"
thread: "box-rellich-subsequence-p-infty"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: ""
note: "Box-Rellich-Subsequence"
lean: "AnalysisBase.Sobolev.box_c1_rellich_subsequence"
commit: ""
---

`AnalysisBase.Sobolev.box_c1_rellich_subsequence` includes the excess hypothesis `(hp : p ≠ ⊤)`, omitting the endpoint $p = \infty$ even though:

1. Both cited sources (Evans 2010, p. 289; Brezis 2011, p. 285) include the compact embedding into $L^\infty$ at $p = \infty$.
2. The exact formalized statement holds at $p = \infty$: on a nondegenerate box $Q = \prod_i [a_i, b_i]$, the uniform $L^\infty$ bound on $u_k$ and its coordinate derivatives gives uniform boundedness and equicontinuity (uniform Lipschitzness) on the compact box $Q$, so Arzelà–Ascoli yields a uniformly convergent subsequence, hence a convergent subsequence in $L^\infty(Q)$ (and the degenerate and $n = 0$ cases are immediate).
3. Under `plan.md` section 7 ("Endpoints still need a reason", decided 22 November 2026) and section 14 ("Endpoints", decided 5 November 2026), omitting $p = \infty$ where the result holds without a counterexample or separate endpoint result is not covered by the restricted-statement ruling.

Recommendation: drop `(hp : p ≠ ⊤)` from `box_c1_rellich_subsequence` and prove the $p = \infty$ case via Arzelà–Ascoli (or add a separate $p = \infty$ result and cite it in the note).
