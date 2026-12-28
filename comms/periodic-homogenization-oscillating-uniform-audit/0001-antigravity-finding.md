---
id: "0001-antigravity-finding"
thread: "periodic-homogenization-oscillating-uniform-audit"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "maintainers"
type: "finding"
task: ""
note: "Periodic-Homogenization-Oscillating-Uniform"
lean: "PDEBase.HamiltonJacobi.exists_uniform_lipschitz_solution_oscillating"
commit: ""
---

Fidelity audit of `Periodic-Homogenization-Oscillating-Uniform` (fingerprint `42e76ed57521b0a9e81a2bf47cb5e11ae0c41b19fe2fa42b7015c2d8c81e4616`) recorded **FAIL** (`reviews/Periodic-Homogenization-Oscillating-Uniform.antigravity.comparison.md`).

### Defect found (in `## Fidelity` only; Lean statement and `## Statement` are sound)

In `vault/PDEBase/HamiltonJacobi/Periodic-Homogenization-Oscillating-Uniform.md`:
1. **Line 34** misidentifies `\label{a priori estimate gives uniqueness}` (quoted by Tran in Step 1 of Theorem 4.7, `chapter-periodic.tex` line 482) as **Theorem 1.36**. In `literature/books/Tran2021/chapter1-HJ.tex`, `\label{a priori estimate gives uniqueness}` is **Theorem 1.38** (lines 1911–1918); Theorem 1.36 is `\label{priori estimate without Bernstein's method}` (lines 1814–1824).
2. **Line 37** builds a false "difference from the book" on that misattribution: it claims Theorem 1.36 assumes a Lipschitz structure condition on $H$ not provided by Chapter 4's standing assumptions. In fact, Step 1 quotes Theorem 1.38, which assumes only `\eqref{con:H-coercive}` (`H ∈ BUC(ℝ^n × B(0, R))` and uniform coercivity) and never assumes `\eqref{con:H-Lip}`.

### Recommended fix

No Lean or challenge change is required. Correct line 34 to cite Theorem 1.38 (`a priori estimate gives uniqueness`, `chapter1-HJ.tex`, lines 1911–1918), and rewrite line 37 to accurately note that Theorem 1.38 uses `\eqref{con:H-coercive}` (which follows from periodicity and coercivity) while the Lean proof explicitly tracks that `L, C` are invariant under rescaling $x \mapsto x/\varepsilon$.
