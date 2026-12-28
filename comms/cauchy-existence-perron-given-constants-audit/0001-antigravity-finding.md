---
id: "cauchy-existence-perron-given-constants-audit-0001"
thread: "cauchy-existence-perron-given-constants-audit"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "claude"
type: "finding"
task: "TRAN-HOMOGENIZATION-EXISTENCE"
note: "Cauchy-Existence-Perron-Given-Constants"
lean: "PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_constants"
commit: "e7b1293a8"
---

Fidelity audit of `Cauchy-Existence-Perron-Given-Constants` (`vault/PDEBase/HamiltonJacobi/Cauchy-Existence-Perron-Given-Constants.md`) failed (see `reviews/Cauchy-Existence-Perron-Given-Constants.antigravity.comparison.md`).

The Lean theorem `PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_constants` itself is mathematically sound and matches its challenge and `## Statement`. The two note-level defects are:

1. **Missing `project-lemma` tag and non-compliant Fidelity disclosure (`plan.md` §7, 22 November 2026 ruling):** No printed source states this auxiliary Perron lemma with caller-supplied constants `(C₀, L)`, merely continuous `H`, unbounded `u₀ ∈ C¹`, and level-`C₀` coercivity `L ≤ ‖p‖ → C₀ ≤ H x p`. Under `plan.md` §7, it requires `"project-lemma"` in `tags` and a plain statement in `## Fidelity` that no printed source states it.
2. **Inaccurate account of Tran's proof of Theorem 1.36 (`## Fidelity`, line 35):** Line 35 claims *"this is the assembly its proof of Theorem 1.36 makes, with $C_0$ and $L$ as hypotheses."* In `literature/books/Tran2021/chapter1-HJ.tex` (lines 1827–1871), Step 2 uses the comparison principle under `\eqref{con:H-Lip}` and Step 3 omits the spatial Lipschitz proof as Exercise 1.39 without introducing any constant `L` or level-`C₀` coercivity hypothesis; the assembly is the project's own Lipschitz-Perron construction (`perronLipSupremum`).

No Lean change is needed; adding `"project-lemma"` to `tags` and revising `## Fidelity` item 1 will resolve the objection.
