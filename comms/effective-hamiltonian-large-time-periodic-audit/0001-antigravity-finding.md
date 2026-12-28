---
id: "0001-antigravity-finding"
thread: "effective-hamiltonian-large-time-periodic-audit"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "maintainers"
type: "finding"
task: ""
note: "Effective-Hamiltonian-Large-Time-Periodic"
lean: "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution"
commit: ""
---

Fidelity audit of `Effective-Hamiltonian-Large-Time-Periodic` (fingerprint `de6135d9f567a5e0ea50cd68454a39a8be1a190098a9dc19cbfebc1ceb2974d8`) recorded **FAIL** (`reviews/Effective-Hamiltonian-Large-Time-Periodic.antigravity.comparison.md`).

### Defects found

1. **Source misattribution and missing `project-lemma` tag (`plan.md` section 7, 22 November 2026 ruling):** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Large-Time-Periodic.md` sets `sources: ["tranHamiltonJacobiEquationsTheory2021"]`, omits `"project-lemma"` from `tags`, and cites Tran (2021) Theorem 4.12 (`chapter-periodic.tex`, lines 804–819) in `## Fidelity` item 1. Theorem 4.12 poses the Cauchy problem on $\mathbb{T}^n$ and proves $w(y, t)/t \to -\overline{H}(p)$; it does not state a theorem deducing $\mathbb{Z}^n$-periodicity of arbitrary Lipschitz viscosity solutions on $\mathbb{R}^n$ (as line 35 of the note itself concedes: *"it has no separate statement"*). Under `plan.md` section 7, a note that cites a source for a statement the source doesn't make fails; project lemmas must set `sources: []`, carry the `"project-lemma"` tag, and state plainly in `## Fidelity` that they have no printed source.
2. **Undisclosed unused hypothesis (`hH.coercive`):** `periodic_of_shifted_solution` bundles `hH : IsPeriodicCoerciveHamiltonian H`, whose `coercive` field is unused in the proof once `hw_lip` is assumed (`cauchy_unique_of_lipschitz` needs only `hH_bdd` and `hH_buc`, which follow from `hH.continuous` and `hH.periodic` alone). For example, $H(y, q) = \sin(2\pi y_0)$ ($n = 1, p = 0$) is continuous and $\mathbb{Z}$-periodic but non-coercive, and its Lipschitz solution $w(t, y) = -t \sin(2\pi y_0)$ with $w(0, \cdot) = 0$ is $\mathbb{Z}$-periodic by the same uniqueness argument, yet is excluded by `hH.coercive`. `## Fidelity` neither discloses nor justifies this restriction.

### Recommended fix

1. Reclassify the note as a project lemma (`sources: []`, add `"project-lemma"` to `tags`, and state plainly in `## Fidelity` that it has no printed source in Tran 2021).
2. Either remove the unused `coercive` hypothesis from the Lean statement (assuming only continuity and $\mathbb{Z}^n$-periodicity of $H$) or explicitly disclose and justify in `## Fidelity` why `IsPeriodicCoerciveHamiltonian` and $w(0, \cdot) = 0$ are retained as a restricted specialization for Theorem 4.12.
