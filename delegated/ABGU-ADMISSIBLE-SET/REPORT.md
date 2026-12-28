# Report: ABGU-ADMISSIBLE-SET

File: `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Existence/AdmissibleSet.lean`.
Everything asked is proved, no `sorry`. Statements are in `PROPOSAL.md`.

Proved: `admissibleSet`, `zero_mem_admissibleSet`, `admissibleSet_nonempty`, `admissibleSet_eq_preimage`,
`isClosed_admissibleSet`, `convex_admissibleSet`, `SPlus`, `isTestPotential_iff_sub_phi0_mem_SPlus`,
`SPlus.toW`, `SPlus.toW_mem_admissibleSet`; helpers `partialX_add`, `partialX_sub`,
`continuousOn_partialX_phi0`, `memLp_partialX_phi0`, `phi0X`, `memLp_partialX_of_contDiffOn`,
`frontier_closedRect`.

Deviations / notes:
- Closedness: the paper takes an a.e. convergent subsequence. I instead write `M₀⁺` as the preimage of
  the closed cone `{f ≥ 0}` in `L^q` (Mathlib `OrderClosedTopology (Lp ..)`, whose proof is that same
  subsequence argument) under the continuous map `w ↦ w_x + φ⁰_x`. Same mathematics, packaged by Mathlib.
- The paper's `0 ∈ M₀⁺` uses `φ⁰_x ≥ 0`; here `φ⁰_x > 0` from `partialX_phi0_pos`.
- Exponent: `q : ℝ≥0∞` with `Fact (1 ≤ q)`; `hH`, `hgrowth` and `l + 1 ≤ q` are not needed, so I did not
  assume them (more general, and no hypothesis the challenge lacks). `convex_admissibleSet` needs no `hdata`.
- No problem found in `Spec/`. The library `RectW1p0` takes the boundary condition as `frontier (Icc ×ˢ Icc)`;
  `frontier_closedRect` identifies this with `boundaryRect T`.
- `SPlus` imposes positivity on the closed rectangle (paper writes `> 0`, domain implicit).

Build (from `examples/AlmadehBakaryanGomesUcer2026`, through `mfg.py with-slot`):
`lake build Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet` -> `Build completed successfully (9056 jobs).`
Full `mfg.py check` not run.
