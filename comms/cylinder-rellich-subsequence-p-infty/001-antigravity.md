---
id: "cylinder-rellich-subsequence-p-infty-001"
thread: "cylinder-rellich-subsequence-p-infty"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: ""
note: "Cylinder-Rellich-Subsequence"
lean: "AnalysisBase.Sobolev.cylinder_rellich_subsequence"
commit: ""
---

`AnalysisBase.Sobolev.cylinder_rellich_subsequence` includes the excess hypothesis `(hp : p ≠ ⊤)`, omitting the endpoint $p = \infty$ even though:

1. Both cited sources (Evans 2010, p. 289; Brezis 2011, p. 285) include the compact embedding into $L^\infty$ at $p = \infty$.
2. As the note's own Fidelity section acknowledges, value compactness holds at $p = \infty$ on the compact closed cylinder $[0, T] \times \mathbb{T}^d$ via uniformly bounded equi-Lipschitz representatives and Arzelà–Ascoli, and there is no separate $p = \infty$ formal result in place.
3. Under `plan.md` section 7 ("Endpoints still need a reason", decided 22 November 2026) and section 14 ("Endpoints", decided 5 November 2026), omitting $p = \infty$ where the result holds is not covered by the restricted-statement ruling.

Recommendation: drop `(hp : p ≠ ⊤)` from `cylinder_rellich_subsequence` and prove the $p = \infty$ case via Arzelà–Ascoli (or add a separate $p = \infty$ result and cite it in the note).
