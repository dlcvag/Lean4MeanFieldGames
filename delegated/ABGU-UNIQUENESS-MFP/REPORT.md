# Report: ABGU-UNIQUENESS-MFP

Proved, no sorry: `Theorems.uniqueness_mfp` (exact challenge signature) with helpers
`uniqMFP_partialX_congr`, `uniqMFP_partialT_congr`, `uniqMFP_partialX_sub_const`,
`uniqMFP_partialT_sub_const`, `uniqMFP_isClassicalMFP_sub_const`, `uniqMFP_reconstructU_congr`.

Argument is the paper's (l. 661-662): normalize each u_i by u_i(0,0), apply
`linking_mfp_to_potential` to both, `uniqueness_associated` to the potentials, read off
m_1 = m_2 and u_1 = u_2 + (u_1(0,0) - u_2(0,0)). No deviation. Nothing left unproved.
No new definitions. `hdata`/`hT` used only via the imported theorems.

Build (from examples/AlmadehBakaryanGomesUcer2026, via with-slot):
`lake build Papers.AlmadehBakaryanGomesUcer2026.UniquenessMFP` -> "Build completed successfully".
Not run: full `lake build` of the package and `mfg.py check`.
