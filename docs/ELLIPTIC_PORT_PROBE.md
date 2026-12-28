# EllipticPDE port probe

**Withdrawn on 17 November 2026** by the owner's decision: the library uses nothing from EllipticPDE, as a dependency or as ported code. See `NOTICE.md` and section 14 of `plan.md`. The text below is kept as the record.

Dated 5 November 2026. Source: `0ccb4cf910ea8f14c63247869d2f640203e03a4f`,
read from `~/WorkLocal/lean4mfg/external/EllipticPDE-0ccb4cf/`. Mathlib: the
clone's pinned `v4.35.0` tree. Build evidence: the supplied
`~/WorkLocal/lean4mfg/probe/ellipticpde/build.log`, `SUMMARY.md`, and probe
`lakefile.toml`. No Lean compiler, Lake command, source modification, or new build
was run for this probe. This is a source inspection and planning report, not a
passing mathematical fidelity audit or a certified port.

The installed Mathlib checkout reports commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`; `lean-toolchain` is
`leanprover/lean4:v4.35.0`. The external source is an unpacked snapshot without
`.git`, so its source-commit identity comes from the supplied packet/probe
provenance, not an independently checked source Git HEAD.

The source has **214 library files and 48,970 physical lines**. The raw log records
**72 built, 8 failed, 134 skipped**. The README tables have **117 rows (18 general,
99 coordinate/result rows)**, including definitions, namespace/file umbrellas and
multiple declarations per row; “about 40 headline theorems” understates review work.
The literal headline import closure covers **187 files / 44,086 lines**.
Module imports overestimate declaration dependencies, sometimes substantially.

The main planning risks are the three weak-derivative encodings, the sign of the
H⁻¹ representation, the transport/conservative drift distinction, and phase
interdependence. The eight queued packets are only partly superseded. None of the
source files exceeds 1,000 lines. See sections 4 and 7 before issuing port packets.

The upstream README contains build/lint commands, the broader phase-0 plan calls
for compilation/stripping, and the eight queued TASK files direct their own workers
to other branches, writes and builds. These are reference data outside this packet;
none was followed. The current TASK's no-compilation and two-file limits control.

## 1. Build result

The raw log supersedes the summary's counts: **72 built, 8 failed, 134 skipped**.
`Analysis/LpInterpolation.lean` built with a warning and was omitted from the
summary's “71”. The summary's 56 error lines comprise **55 source diagnostics plus
the final `error: build failed`**. Appendix A identifies every module's state;
every skipped module has at least one failed ancestor in its import closure.

The probe is an unmodified *source* build, but not an identical-configuration
upstream build. Upstream `lean/lakefile.toml` sets `relaxedAutoImplicit = false`;
the probe additionally sets **`autoImplicit = false`**. Most errors expose
unbound variables under this stricter setting. They are not evidence that the
mathematics or the new module syntax is incompatible with stable Lean.

| Failing module | Diagnostics | Cause groups, with examples from build.log |
|---|---:|---|
| `Analysis/FrechetKolmogorov.lean` | 16 | Other/configuration: 15 unknown `n` diagnostics, starting 687:64, plus a positivity cascade at 696:25. Explicit dimension binders are needed. |
| `Analysis/LpExtendByZero.lean` | 4 | Changed signature: 42:55 and 82:60 pass `MeasurableSet s` where `NullMeasurableSet s μ` is now needed; each has a follow-on unsolved goal. Candidate repair: `hs.nullMeasurableSet`. |
| `Embedding/WeakGradUnique.lean` | 2 | Other/configuration: undeclared `Ω` at 46:32 and 47:71 in `integrable_mul_of_locallyIntegrableOn`. |
| `Embedding/RayIntegral.lean` | 15 | Module visibility/import hygiene (2): unknown `integral_zpow` at 119:6 and associated goal at 111:68. Other/configuration (13): 12 unknown `a` diagnostics from 519:65 plus a goal at 523:62. |
| `Embedding/WeakSobolev.lean` | 2 | Changed signature: `hB : MeasurableSet B` supplied to `eLpNorm_indicator_eq_eLpNorm_restrict` at 104:71, plus goal at 97:71. Candidate: `hB.nullMeasurableSet`. |
| `Extension/C1Test.lean` | 14 | Other/configuration: 13 unknown `d` diagnostics from 54:81 plus a derivative/convolution goal at 58:61. |
| `Analysis/LqEulerLagrange.lean` | 1 | Module visibility/import hygiene: unavailable `HasDerivAt.rpow_const` at 169:14, reported through its reducible `HasFDerivAtFilter` type. |
| `Existence/ClassicalMaximum.lean` | 1 | Module visibility/import hygiene: unavailable `ContDiff.inner` at 364:61, reported through `ContDiffWithinAt.match_1`. |

Totals, including cascading goals: **6 changed-signature, 4 module/import-visibility,
45 other/configuration, 0 confirmed rename, 0 fatal linter diagnostics**. These
are not 55 independent fixes.

The supposedly missing declarations still exist at the pin:

| Declaration | Pinned Mathlib file:line | Verification |
|---|---|---|
| `MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict` | `Mathlib/MeasureTheory/Function/LpSeminorm/Indicator.lean:38` | Premise is explicitly `NullMeasurableSet`; measurable implies null-measurable. |
| `intervalIntegral.integral_zpow` | `Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean:167` | Still available, with the needed power-integral formula. |
| `HasDerivAt.rpow_const` | `Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean:696` | Nonzero-or-exponent premise and derivative formula match the intended use. |
| `ContDiff.inner` | `Mathlib/Analysis/InnerProductSpace/Calculus.lean:82` | Explicit scalar argument and two smoothness premises remain. |

For the last three, the defining file is reachable through all imports but not
through the failing module's public-import closure; for example, the path through
`Pow/Integral.lean` to `Integrals/Basic.lean` is private. Direct imports or the
project's `import Mathlib` are candidate repairs, **not tested fixes**.
The successful interpolation file warns at line 94 that
`MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm` is deprecated in favor of
`MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm`. RayIntegral also has unused/unreachable
tactic warnings. Warnings about `sorry` after failed elaboration do not show
literal `sorry` proofs in source.

All 214 library files contain `module`, `public import` and
`@[expose] public section`; 72 successful builds establish that these forms work
at the pin. The log does **not** test stripping them. For project packaging:

1. Remove `module`; replace narrow Mathlib imports with `import Mathlib`.
2. Translate every required project `public import` to an ordinary import of its
   ported destination. `import Mathlib` does not replace source-local dependencies.
3. Replace `@[expose] public section` with an ordinary section or remove it with
   matched scope changes; preserve namespace, private, noncomputable and local scopes.
4. Make all variables explicit; do not hide these errors by enabling auto-implicit
   parameters. Review notation and options against the project scanner.
5. Recompile the actual port later under its authorized packet, then run the normal
   kernel/axiom checks. The present evidence cannot certify a stripped build or
   exclude further errors in the 134 skipped modules.

## 2. Import closures

### Method and notation

Count every physical line, including blanks, comments and headers, once per file.
Sort all `lean/EllipticPdes/**/*.lean` paths lexicographically and assign F001–F214.
Strip nested block comments and line comments, read `import` / `public import`
lines, retain only `EllipticPdes.*` edges, and recursively take their union.
All local imports resolve; the graph is acyclic. No Mathlib files contribute to
these line totals. Appendix A records every file, direct edge and build state,
so the sets below are independently reconstructible without running Lean.

For a file F, `I(F)` is its transitive imports **excluding F**. A declaration's
complete source closure is `{F} ∪ I(F)`. Appendix B gives the explicit set and
both line counts for every headline root. Inclusive ID ranges denote every ID
between their endpoints, not an approximate group. Multiple declarations in a file
share its closure; shared files count only once in a union. These are **file-import
closures**, not elaborated declaration closures or proposed amounts to copy.

All declaration names in the next tables have the exact common prefix
`EllipticPdes.`, omitted to keep the table readable. `Fnnn:L` gives the containing
file and its physical declaration line. A reference to `I(Fnnn)` resolves to the
explicit set and totals in Appendix B.

The README's `Variational` is a namespace, not a declaration: row G11 expands it
into principal/higher/eigen-family and abstract spectral representatives. G12 expands
all seven bounded-Haar theorem names. G18 replaces the four file references by named
main results and adds the actual Young estimate from `Embedding/Convolution.lean`;
`Analysis/Mollifier.lean` itself supplies mollifiers, not the Young theorem.

### Every README headline

The table follows the declarations literally named in each README row; some row
labels describe a larger family than that one declaration proves. Companion
results include `Embedding.interior_holder_estimate_two` (F039:231) and
`Embedding.interior_holder_estimate` (F039:261),
`Sobolev.solOp_finiteDimensional_eigenspace` (F205:86),
`Sobolev.dirichlet_finiteDimensional_eigenspace_of_bounded` (F205:100),
`Extension.hasWeakGradOn_comp_reflect` (F084:142),
`Embedding.hasWeakGradOn_negPart` (F024:140),
`Embedding.exists_const_holderOnWith_domain_ideal` (F044:158),
`Embedding.exists_const_holderOnWith_domain_free` (F044:185), and
`Embedding.exists_const_holderOnWith_of_gradClosed_of_bound` (F038:128).
All these files are already in the union; the 187-file count is unchanged.

| Row | README result | Exact declaration suffix → file:line (closure) |
|---|---|---|
| G01 | A continuous weak derivative is the Fréchet derivative | `HasWeakFDerivOn.hasFDerivAt` → F194:198 (`I(F194)`) |
| G02 | Weak derivative, uniqueness and bridges to the coordinate predicates | `HasWeakFDerivOn` → F193:66 (`I(F193)`)<br>`HasWeakFDerivOn.ae_eq` → F193:139 (`I(F193)`) |
| G03 | Graph space, `W^{1,2}` and `H_0^1` | `H1Graph` → F186:55 (`I(F186)`)<br>`H1Graph.W12` → F186:392 (`I(F186)`)<br>`H1Graph.H01` → F186:396 (`I(F186)`) |
| G04 | Poincaré inequality on a slab and on a bounded set | `Poincare.integral_sq_le_of_tsupport_subset_slab` → F111:43 (`I(F111)`)<br>`H1Graph.poincare_H01_of_bounded` → F109:92 (`I(F109)`) |
| G05 | Rellich-Kondrachov on a bounded set | `H1Graph.embL2_isCompact` → F209:53 (`I(F209)`) |
| G06 | Gårding inequality | `DivForm.FullEllipticOp.garding` → F093:86 (`I(F093)`) |
| G07 | Existence and uniqueness after a shift, and for a nonnegative zeroth-order term | `DivForm.FullEllipticOp.weak_solution` → F093:132 (`I(F093)`)<br>`DivForm.FullEllipticOp.weak_solution_of_nonneg_zeroth_of_bounded` → F056:42 (`I(F056)`) |
| G08 | Fredholm alternative and transpose solvability | `DivForm.FullEllipticOp.fredholm_alternative_of_bounded` → F023:46 (`I(F023)`)<br>`DivForm.FullEllipticOp.solvable_iff_orthogonal_transpose_of_bounded` → F023:63 (`I(F023)`) |
| G09 | Exceptional set and resolvent bound | `DivForm.FullEllipticOp.existence_three_of_bounded` → F023:81 (`I(F023)`)<br>`DivForm.FullEllipticOp.resolvent_bound_of_bounded` → F023:91 (`I(F023)`) |
| G10 | Spectral theorem for a symmetric operator | `DivForm.FullEllipticOp.symmetric_spectral_of_bounded` → F023:103 (`I(F023)`) |
| G11 | Abstract Fredholm and spectral layers on a Hilbert space | `GardingForm` → F103:45 (`I(F103)`)<br>`Variational.exists_principal_eigenpair` → F214:329 (`I(F214)`)<br>`Variational.exists_higher_eigenpair` → F204:216 (`I(F204)`)<br>`Variational.exists_eigen_family` → F202:99 (`I(F202)`)<br>`Variational.orthogonal_iSup_eigenspace_solOp` → F212:128 (`I(F212)`) |
| G12 | The same bounded-domain theorems for any additive Haar measure | `DivForm.FullEllipticOp.fredholm_alternative_of_bounded_haar` → F022:46 (`I(F022)`)<br>`DivForm.FullEllipticOp.fredholm_unique_imp_exists_of_bounded_haar` → F022:54 (`I(F022)`)<br>`DivForm.FullEllipticOp.solvable_iff_orthogonal_transpose_of_bounded_haar` → F022:63 (`I(F022)`)<br>`DivForm.FullEllipticOp.notMem_sigmaSet_iff_solvable_of_bounded_haar` → F022:70 (`I(F022)`)<br>`DivForm.FullEllipticOp.existence_three_of_bounded_haar` → F022:81 (`I(F022)`)<br>`DivForm.FullEllipticOp.resolvent_bound_of_bounded_haar` → F022:91 (`I(F022)`)<br>`DivForm.FullEllipticOp.symmetric_spectral_of_bounded_haar` → F022:103 (`I(F022)`) |
| G13 | Interior smoothness of weak solutions | `DivForm.FullEllipticOp.interior_smooth` → F147:106 (`I(F147)`)<br>`DivForm.FullEllipticOp.exists_weakSolution_interior_smooth` → F147:147 (`I(F147)`) |
| G14 | `H⁻¹` as `f₀ - div F` with the minimal norm | `H1Graph.hneg_characterization` → F097:132 (`I(F097)`) |
| G15 | Difference quotients along a vector | `Regularity.diffQuotAlong` → F133:81 (`I(F133)`) |
| G16 | Hopf lemma, weak maximum and comparison principles | `Classical.hopf_lemma` → F063:610 (`I(F063)`)<br>`Classical.nondivOperator.weak_maximum_principle` → F055:498 (`I(F055)`)<br>`Classical.nondivOperator.comparison_principle` → F055:601 (`I(F055)`) |
| G17 | Campanato's characterisation of Hölder continuity | `Campanato.Haar.campanato_holderOnWith` → F020:178 (`I(F020)`) |
| G18 | Morrey, Gagliardo-Nirenberg, Young, chain rule | `Embedding.exists_holderOnWith_of_hasWeakFDerivOn` → F040:622 (`I(F040)`)<br>`Embedding.exists_eLpNorm_le_of_hasWeakFDerivOn_top` → F053:50 (`I(F053)`)<br>`mollifier` → F011:46 (`I(F011)`)<br>`HasWeakFDerivOn.comp_contDiff` → F050:266 (`I(F050)`)<br>`Embedding.eLpNorm_convolution_le_of_integral_eq_one` → F027:123 (`I(F027)`) |
| R01 | Weak derivative of every order with its uniqueness and linearity | `Sobolev.HasWeakDeriv` → F195:243 (`I(F195)`)<br>`Sobolev.HasWeakDeriv.ae_eq` → F195:302 (`I(F195)`) |
| R02 | $W^{k,p}(U)$ for $1 \le p \le \infty$ and its completeness | `Sobolev.Wkp` → F196:114 (`I(F196)`)<br>`Sobolev.Wkp.completeSpace` → F196:133 (`I(F196)`) |
| R03 | $H^k(U)$ and $W_0^{k,p}(U)$ | `Sobolev.Hk` → F197:58 (`I(F197)`)<br>`Sobolev.W0kp` → F197:126 (`I(F197)`)<br>`Sobolev.W0kp_le_Wkp` → F197:163 (`I(F197)`) |
| R04 | Existence and uniqueness of the weak solution | `Sobolev.FullEllipticOp.weak_solution_L2_of_nonneg_zeroth_of_bounded` → F061:258 (`I(F061)`) |
| R05 | Gårding inequality | `Sobolev.FullEllipticOp.garding` → F061:63 (`I(F061)`) |
| R06 | Fredholm alternative: a nontrivial kernel or unique solvability for every datum | `Sobolev.FullEllipticOp.fredholm_alternative` → F102:120 (`I(F102)`) |
| R07 | Finite-dimensional kernel | `Sobolev.FullEllipticOp.finiteDimensional_solSpace` → F102:67 (`I(F102)`) |
| R08 | Kernel and adjoint kernel of equal dimension | `Sobolev.FullEllipticOp.finrank_solSpaceStar_eq_finrank_solSpace` → F102:111 (`I(F102)`) |
| R09 | Solvability exactly when the datum annihilates the adjoint kernel | `Sobolev.FullEllipticOp.solvable_iff_orthogonal_solSpaceStar` → F102:100 (`I(F102)`) |
| R10 | Resolvent bound | `Sobolev.FullEllipticOp.resolvent_bound` → F213:83 (`I(F213)`) |
| R11 | Spectral compactness | `Sobolev.spectrum_compact_operator` → F200:199 (`I(F200)`) |
| R12 | Interior $H^2$ regularity | `Regularity.interior_H2_estimate` → F142:111 (`I(F142)`) |
| R13 | Higher interior regularity at every order | `Regularity.higher_interior_regularity` → F137:476 (`I(F137)`) |
| R14 | Infinite differentiability in the interior | `Regularity.interior_smooth` → F146:153 (`I(F146)`) |
| R15 | The pointwise equation of the smooth representative | `Regularity.weakSolution_ae_eq_of_contDiffOn` → F174:286 (`I(F174)`) |
| R16 | Classical solvability in the interior | `Regularity.exists_weakSolution_interior_classical` → F174:345 (`I(F174)`) |
| R17 | Interior Hölder continuity at exponent $\tfrac12$ in dimensions one to three | `Embedding.interior_holder_estimate_one` → F039:103 (`I(F039)`) |
| R18 | Interior Hölder continuity of finite order in every dimension | `Regularity.exists_contDiffOn_holder_ball` → F144:114 (`I(F144)`) |
| R19 | The same estimate for the weak solution | `Regularity.interior_holder_of_weakSolution` → F145:63 (`I(F145)`) |
| R20 | Sobolev embedding of $H_0^1(\Omega)$ | `Embedding.eLpNorm_le_of_mem_H01` → F035:222 (`I(F035)`) |
| R21 | Integrability of the weak solution above $L^2$ | `Embedding.eLpNorm_weakSolution_le` → F048:54 (`I(F048)`) |
| R22 | Rellich-Kondrachov below the critical exponent | `Embedding.rellichEmbL_isCompact_of_lt` → F042:244 (`I(F042)`) |
| R23 | Weak sequential compactness | `Analysis.exists_weakLimit` → F015:151 (`I(F015)`) |
| R24 | Direct method under a subcritical constraint | `Embedding.exists_minimiser_of_lt` → F028:73 (`I(F028)`) |
| R25 | Euler-Lagrange equation of that minimiser | `Embedding.exists_weakSolution_semilinear_of_lt` → F028:123 (`I(F028)`) |
| R26 | The same equation with no lower-order term | `Embedding.exists_weakSolution_dirichlet_of_lt` → F029:86 (`I(F029)`) |
| R27 | Variational principle for the principal eigenvalue | `Sobolev.exists_principal_eigenpair` → F214:447 (`I(F214)`) |
| R28 | Later eigenvalues by constrained minimisation | `Sobolev.exists_higher_eigenpair` → F204:288 (`I(F204)`) |
| R29 | The eigenvalue sequence | `Sobolev.exists_eigen_family` → F202:183 (`I(F202)`) |
| R30 | Dirichlet spectrum of the unit ball | `Sobolev.dirichlet_principal_eigenpair_ball` → F199:396 (`I(F199)`) |
| R31 | Positivity and finite multiplicity of the Dirichlet eigenvalues | `Sobolev.weak_eigenvalue_pos` → F205:79 (`I(F205)`) |
| R32 | Optimal constant in the Poincaré inequality | `Sobolev.dirichlet_poincare_sharp` → F214:481 (`I(F214)`) |
| R33 | Local step of global approximation | `Extension.tendsto_eLpNorm_translate_convolution_sub` → F087:70 (`I(F087)`) |
| R34 | Continuity of translation in $L^p$ | `Analysis.tendsto_eLpNorm_translate_sub` → F008:77 (`I(F008)`) |
| R35 | The two rigid motions of the extension operator | `Extension.hasWeakGradOn_comp_translate` → F088:58 (`I(F088)`) |
| R36 | The shear the extension operator runs on | `Extension.hasWeakGradOn_comp_shear` → F086:162 (`I(F086)`) |
| R37 | Local half of the extension operator | `Extension.hasWeakGradOn_chartExt` → F069:217 (`I(F069)`) |
| R38 | The $C^1$ boundary hypothesis | `Extension.HasC1Boundary` → F070:381 (`I(F070)`) |
| R39 | The unit ball as an instance of it | `Extension.hasC1Boundary_ball` → F067:194 (`I(F067)`) |
| R40 | Relabelling and reorientation | `Extension.hasWeakGradOn_comp_linearIsometry` → F080:53 (`I(F080)`) |
| R41 | First step of the patching | `Extension.hasWeakGradOn_mul_cutoff_inter` → F083:91 (`I(F083)`) |
| R42 | The finite chart cover | `Extension.exists_finite_chart_cover` → F070:425 (`I(F070)`) |
| R43 | Partition of unity over that cover | `Extension.nonempty_boundaryPartition` → F082:112 (`I(F082)`) |
| R44 | The local extension | `Extension.exists_localExtension` → F079:376 (`I(F079)`) |
| R45 | The glued extension | `Extension.exists_extension` → F081:261 (`I(F081)`) |
| R46 | The support clause | `Extension.exists_extension_subset` → F081:381 (`I(F081)`) |
| R47 | The norm bound of clause (iii) | `Extension.exists_extension_subset_bound` → F081:354 (`I(F081)`) |
| R48 | The operator as a linear map | `Extension.extLinear` → F078:55 (`I(F078)`) |
| R49 | The operator between the Sobolev spaces | `Extension.exists_extW12` → F076:269 (`I(F076)`) |
| R50 | Global approximation by functions smooth up to the boundary | `Extension.exists_smooth_tendsto_of_hasWeakGradOn` → F075:94 (`I(F075)`) |
| R51 | Density of the smooth functions in $H^1(\Omega)$ | `Extension.exists_smooth_tendsto_of_mem_W12` → F075:199 (`I(F075)`) |
| R52 | Rellich-Kondrachov on $H^1(\Omega)$ | `Sobolev.embW12_isCompact` → F211:258 (`I(F211)`) |
| R53 | Poincaré's inequality with the mean subtracted | `Sobolev.poincare_wirtinger` → F207:242 (`I(F207)`) |
| R54 | Poincaré's inequality on a ball | `Sobolev.poincare_ball` → F206:294 (`I(F206)`) |
| R55 | Chain rule for weak gradients | `Embedding.hasWeakGradOn_comp` → F024:107 (`I(F024)`) |
| R56 | Weak gradient of the positive part | `Embedding.hasWeakGradOn_posPart` → F024:121 (`I(F024)`) |
| R57 | Weak gradients of the negative part and the absolute value | `Embedding.hasWeakGradOn_abs` → F024:150 (`I(F024)`) |
| R58 | The weak gradient vanishes on level sets | `Embedding.ae_eq_zero_of_eq_const_of_hasWeakGradOn` → F024:165 (`I(F024)`) |
| R59 | The weak maximum principle | `Sobolev.weak_maximum_principle` → F065:189 (`I(F065)`) |
| R60 | Compactly supported classes lie in $H^1_0$ | `Sobolev.mem_H01_of_hasCompactSupport` → F192:78 (`I(F192)`) |
| R61 | Truncation in $H^1_0$ | `Sobolev.exists_mem_H01_posPart_sub_const` → F192:123 (`I(F192)`) |
| R62 | The weak maximum principle in $H^1_0$ | `Sobolev.weak_maximum_principle_H01` → F192:152 (`I(F192)`) |
| R63 | Uniqueness of the generalised Dirichlet problem | `Sobolev.eq_zero_of_weakSolution_H01` → F192:172 (`I(F192)`) |
| R64 | The weak maximum principle with a transport term | `Sobolev.weak_maximum_principle_transport` → F066:90 (`I(F066)`) |
| R65 | The classical weak maximum principle | `Classical.weak_maximum_principle` → F055:849 (`I(F055)`) |
| R66 | The classical weak minimum principle | `Classical.weak_minimum_principle` → F055:865 (`I(F055)`) |
| R67 | The classical weak maximum principle with $c \ge 0$ | `Classical.weak_maximum_principle_of_nonneg` → F055:882 (`I(F055)`) |
| R68 | The classical weak minimum principle with $c \ge 0$ | `Classical.weak_minimum_principle_of_nonneg` → F055:901 (`I(F055)`) |
| R69 | The strict maximum principle | `Classical.not_isLocalMax_of_nondivOp_neg` → F055:922 (`I(F055)`) |
| R70 | The comparison principle | `Classical.comparison_principle` → F055:935 (`I(F055)`) |
| R71 | Bound of a solution by its boundary values | `Classical.abs_le_of_nondivOp_eq_zero` → F055:955 (`I(F055)`) |
| R72 | Hopf's lemma | `Classical.hopf_lemma` → F063:610 (`I(F063)`) |
| R73 | The strong maximum principle | `Classical.strong_maximum_principle` → F063:636 (`I(F063)`) |
| R74 | The strong maximum principle with $c \ge 0$ | `Classical.strong_maximum_principle_of_nonneg` → F063:658 (`I(F063)`) |
| R75 | Uniqueness for the classical Dirichlet problem | `Classical.dirichlet_unique` → F055:973 (`I(F055)`) |
| R76 | Hopf's lemma at a zero boundary value | `Classical.hopf_lemma_of_zero` → F064:297 (`I(F064)`) |
| R77 | The strong maximum principle at a zero maximum | `Classical.strong_maximum_principle_of_zero` → F064:322 (`I(F064)`) |
| R78 | The avoidance principle | `Classical.avoidance_principle` → F064:342 (`I(F064)`) |
| R79 | Tangency at a boundary point forces equality | `Classical.eq_of_eq_of_fderiv_eq` → F064:364 (`I(F064)`) |
| R80 | Uniqueness for the classical Neumann problem | `Classical.neumann_unique` → F064:390 (`I(F064)`) |
| R81 | A priori bound from the maximum principle | `Classical.apriori_bound_abs` → F054:250 (`I(F054)`) |
| R82 | The strong maximum principle for subharmonic functions | `Classical.strong_maximum_principle_subharmonic` → F062:219 (`I(F062)`) |
| R83 | Difference quotients and weak derivatives | `Regularity.weakDeriv_of_diffQuot_bounded` → F132:549 (`I(F132)`) |
| R84 | Additivity of a weak gradient | `Embedding.HasWeakGradOn.add_of_locallyIntegrableOn` → F024:66 (`I(F024)`) |
| R85 | Completeness of $W^{1,2}$ | `Sobolev.instCompleteSpaceW12` → F184:366 (`I(F184)`) |
| R86 | Completeness of $H^1_0$ | `Sobolev.instCompleteSpaceH01` → F184:443 (`I(F184)`) |
| R87 | Existence for the shifted problem $Lu + \mu u = f$ | `Sobolev.FullEllipticOp.weak_solution` → F061:96 (`I(F061)`) |
| R88 | Rellich compactness of $H^1_0$ into $L^2$ | `Sobolev.embL2_isCompact` → F208:207 (`I(F208)`) |
| R89 | The Fredholm alternative for a compact operator | `Sobolev.fredholm_alternative_compact` → F098:393 (`I(F098)`) |
| R90 | Morrey's inequality on a ball | `Embedding.morrey_ball` → F040:870 (`I(F040)`) |
| R91 | Gagliardo-Nirenberg-Sobolev on a bounded $C^1$ domain | `Embedding.exists_eLpNorm_sobolevConj_le_domain` → F033:73 (`I(F033)`) |
| R92 | Sobolev ladder on that domain | `Embedding.exists_const_memLp_of_gradClosed_domain` → F031:66 (`I(F031)`) |
| R93 | Hölder continuity up to the boundary | `Embedding.exists_const_holderOnWith_of_gradClosed_domain` → F030:153 (`I(F030)`) |
| R94 | Clause (ii) with classical derivatives | `Embedding.exists_const_contDiffOn_holderOnWith_of_gradClosed_domain` → F032:57 (`I(F032)`) |
| R95 | Both clauses of the order-$k$ embedding on a bounded $C^1$ domain | `Embedding.exists_const_memLp_of_gradClosed_domain_ideal` → F044:78 (`I(F044)`) |
| R96 | Both cases of the order-$k$ embedding off $p = 2$ | `Embedding.exists_holderOnWith_of_gradClosed_general` → F037:60 (`I(F037)`) |
| R97 | Sobolev ladder off $p = 2$ | `Embedding.memLp_of_gradClosed_general` → F045:296 (`I(F045)`) |
| R98 | The two general Sobolev estimates with their constants | `Embedding.exists_const_eLpNorm_le_of_gradClosed_fullStep` → F045:384 (`I(F045)`) |
| R99 | Hölder exponent in even dimension | `Embedding.exists_holderOnWith_of_gradClosed_even` → F037:133 (`I(F037)`) |

### Phase groups 1–8

The phase descriptions are prose, so their roots are fixed explicitly below.
Phase 1 counts source containers of definitions, **not** the lines of a future
statements-only Spec. Phases 2–8 include the relevant source-area helpers even when
no README row names them; phase 6 excludes `Regularity/Boundary/`, and phase 8
includes nonzero-boundary Rellich/Poincaré. The sets are independent, not cumulative;
their sizes must not be added. Section 7 factors them into smaller packets.

| Phase | Root files | Root-inclusive transitive set | Files | Lines |
|---|---|---|---:|---:|
| 1 | F060, F090, F184–F186, F193, F197 | F004–F005, F007, F012–F014, F052, F056, F060–F061, F089–F090, F092–F093, F095, F104–F109, F111, F116, F118–F122, F124, F130, F132–F133, F138–F143, F175–F176, F184–F187, F193, F195–F197 | 48 | 11,907 |
| 2 | F104–F111, F187–F189, F191, F197–F198, F209–F210 | F003–F005, F007, F012–F014, F052, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F111, F116, F118–F122, F124, F130, F132–F133, F138–F143, F175–F176, F184–F189, F191, F193, F195–F198, F208–F210, F212 | 63 | 14,564 |
| 3 | F056, F059–F061, F089–F097 | F007, F012–F013, F056, F059–F061, F089–F097, F104–F109, F111, F184–F187, F189, F193 | 29 | 5,900 |
| 4 | F016, F022–F023, F098–F103, F199–F205, F212–F214 | F001–F007, F009–F016, F022–F023, F027–F028, F035, F040–F042, F047, F052, F056, F060–F061, F089–F090, F092–F093, F095, F098–F109, F111, F184–F189, F193–F194, F199–F205, F208–F210, F212–F214 | 67 | 15,583 |
| 5 | F024, F050, F054–F055, F057–F058, F062–F066, F190, F192 | F007, F011–F013, F024, F027, F033–F036, F040–F041, F050–F058, F060–F066, F068–F072, F074–F075, F077, F079–F086, F089–F090, F092–F093, F095, F104–F109, F111, F184–F187, F189–F190, F192–F194 | 65 | 18,267 |
| 6 | F116–F183 | F003–F005, F007, F011–F014, F023–F025, F027, F033–F035, F038, F040–F041, F043, F045, F049–F053, F056–F057, F060–F061, F065, F068–F086, F089–F095, F098–F109, F111, F116–F187, F189–F190, F192–F194, F200–F201, F203, F208–F209, F212 | 152 | 34,686 |
| 7 | F017–F021, F024–F053 | F001–F007, F009–F015, F017–F021, F024–F053, F056, F060–F061, F068–F072, F074, F077, F079–F086, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F116, F118–F122, F124, F130, F132–F133, F139–F143, F175–F176, F184–F187, F193–F194, F208, F212 | 109 | 26,174 |
| 8 | F067–F088, F112–F115, F206–F207, F211 | F001, F003–F005, F007–F008, F011–F014, F026–F027, F033–F035, F040–F041, F051–F053, F056, F060–F061, F067–F090, F092–F093, F095, F098–F099, F101–F109, F111–F116, F118–F122, F124, F130, F132–F134, F139–F143, F154, F171, F175–F176, F184–F187, F193–F194, F206–F208, F211–F212 | 97 | 23,660 |

The ordering is not a clean file-level DAG. `Sobolev/WeakDerivMulti.lean`
imports `Regularity/HigherWeakDeriv.lean`, so `Wkp0.lean` already has a
48-file / 11,907-line closure. `Spectrum/RellichDischarge.lean` imports form/Fredholm
material along with the compact embedding. Transport maximum principles need H¹₀
Sobolev embeddings; smooth and Hölder regularity need Morrey/ladder results. Domain
Sobolev/Hölder statements import the extension operator. Extract weak-derivative
interfaces, split mixed adapter files, and schedule these prerequisite slices before
their consumers; importing whole source files in phase-number order will fail.

### Files no table headline imports

This means outside the literal union of the explicitly resolved table roots above,
not “mathematically useless”. There are 27 files / 4,884 lines:

| File ID | File | Lines | Treatment |
|---|---|---:|---|
| F016 | `BoundedInstances.lean` | 71 | Drop from strict headline-only port; retain only a demonstrated adapter/target |
| F019 | `Campanato/Converse.lean` | 214 | Select separately if the converse/iff characterization is wanted |
| F046 | `Embedding/SobolevLadderCompactSupport.lean` | 155 | Drop from strict headline-only port; retain only a demonstrated adapter/target |
| F059 | `Existence/Existence.lean` | 97 | Drop from strict headline-only port; retain only a demonstrated adapter/target |
| F096 | `Form/Hneg.lean` | 208 | Drop from strict headline-only port; retain only a demonstrated adapter/target |
| F110 | `Poincare/OneDim.lean` | 30 | Drop from strict headline-only port; retain only a demonstrated adapter/target |
| F112 | `Regularity/Boundary/HalfBall.lean` | 131 | Defer: phase-8 foundations; no boundary H² headline proved |
| F113 | `Regularity/Boundary/TangentialDiffQuotient.lean` | 250 | Defer: phase-8 foundations; no boundary H² headline proved |
| F114 | `Regularity/Boundary/TangentialDiffQuotientMem.lean` | 185 | Defer: phase-8 foundations; no boundary H² headline proved |
| F115 | `Regularity/Boundary/WeakQuotientRule.lean` | 266 | Defer: phase-8 foundations; no boundary H² headline proved |
| F123 | `Regularity/CoeffLipWeakGrad.lean` | 128 | Drop from strict headline-only port; retain only a demonstrated adapter/target |
| F148 | `Regularity/InteriorSmoothGlobal.lean` | 64 | Keep only for explicitly selected local-data targets |
| F150 | `Regularity/IteratedNorm.lean` | 104 | Drop from strict headline-only port; retain only a demonstrated adapter/target |
| F155 | `Regularity/Local/Caccioppoli.lean` | 92 | Keep only for explicitly selected local-data targets |
| F156 | `Regularity/Local/Classical.lean` | 300 | Keep only for explicitly selected local-data targets |
| F157 | `Regularity/Local/Datum.lean` | 215 | Keep only for explicitly selected local-data targets |
| F158 | `Regularity/Local/Evans.lean` | 168 | Keep only for explicitly selected local-data targets |
| F159 | `Regularity/Local/HigherInterior.lean` | 255 | Keep only for explicitly selected local-data targets |
| F160 | `Regularity/Local/InteriorH2.lean` | 266 | Keep only for explicitly selected local-data targets |
| F161 | `Regularity/Local/InteriorSmooth.lean` | 95 | Keep only for explicitly selected local-data targets |
| F162 | `Regularity/Local/Reduction.lean` | 369 | Keep only for explicitly selected local-data targets |
| F163 | `Regularity/Local/WeakSolution.lean` | 374 | Keep only for explicitly selected local-data targets |
| F168 | `Regularity/Localise/FiniteOrder.lean` | 208 | Keep only for explicitly selected local-data targets |
| F173 | `Regularity/OuterCutoffTower.lean` | 111 | Keep only for explicitly selected local-data targets |
| F179 | `Regularity/TestFnCut.lean` | 128 | Keep only for explicitly selected local-data targets |
| F191 | `Sobolev/GraphLimits.lean` | 111 | Drop from strict headline-only port; retain only a demonstrated adapter/target |
| F198 | `Sobolev/WkpBridge.lean` | 289 | Select bridge explicitly to connect reviewed encodings |

## 3. Overlap with Mathlib and Lean4MFG

Classification is at the **mathematical-core/file** level. “In Mathlib” and
“in our library” allow a thin signature adapter; “port” means no verified replacement
for the whole result was found, not a proof of absence. All positive Mathlib
claims below were checked against local declarations and hypotheses. Short source
namespaces below have the common prefix `EllipticPdes.`. Search-only
candidates are not counted as verified replacements. Paths in the next tables
are source-relative.

### Every Analysis, Poincare and Sobolev file

| File | Classification | Decision and hypothesis comparison |
|---|---|---|
| `Analysis/Dilation.lean` | **port** | Combined scaling, derivative and support API; no exact replacement verified. |
| `Analysis/DirectMethodForm.lean` | **port** | `Analysis.exists_bilin_minimiser`: symmetric coercive Hilbert form, compact constraint map into a normed space, nonempty unit constraint. Reuse our weak compactness; generic Ekeland is not this result. |
| `Analysis/EuclideanFunctionalNorm.lean` | **in Mathlib** | `OrthonormalBasis.sum_sq_norm_inner_right` with `InnerProductSpace.toDual` yields the finite-dimensional real functional norm identity (M1); keep only its coordinate wrapper. |
| `Analysis/FrechetKolmogorov.lean` | **in our library** | `AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz`, `lean/AnalysisBase/Lp/KolmogorovRiesz.lean:555`. Source is p=2, bounded support, Lipschitz translation modulus; ours covers 1≤p<∞ with uniform tails and translation continuity. Fixed support gives zero tails; the modulus supplies continuity. Index the family by its subtype. Preserve small `transL2_sub_le_of_tendsto'` / `transL2_sub_le_of_tendsto` adapters if used; drop the 780-line compactness proof. |
| `Analysis/LpExtendByZero.lean` | **port** | Bundled `MeasureTheory.lpExtendByZero` is new glue. M7 supplies indicator/restriction facts; not a verified bundled isometry replacement. |
| `Analysis/LpInterpolation.lean` | **in our library** | `AnalysisBase.Lp.eLpNorm_lyapunov`, `lean/AnalysisBase/Lp/Lyapunov.lean:29`, permits infinite exponents and endpoint weights; source uses finite nonzero exponents/strict weights. Substitute 1−θ and translate the real reciprocal equation to ENNReal. |
| `Analysis/LpTranslation.lean` | **port** | Quantitative gradient bound on translation differences, stronger than mere continuity of translations. |
| `Analysis/LpTranslationContinuity.lean` | **in Mathlib** | `MeasureTheory.Lp.instContinuousVAddDomAddAct` yields the class-norm convergence; convert to eLpNorm. Both require p<∞ (M2). |
| `Analysis/LqDerivative.lean` | **port** | Differentiation of ∫ abs(u+tv)^p needs finite p>1 and an integrable dominating function; generic differentiation under the integral is only an ingredient. |
| `Analysis/LqEulerLagrange.lean` | **port** | Quadratic/bilinear constrained-minimum Euler–Lagrange calculation. |
| `Analysis/Mollifier.lean` | **port** | Radius family, norm bounds, explicit support thickening; reuse verified Mathlib smoothness/support primitives (M3). |
| `Analysis/PoincareInequality.lean` | **port** | `Analysis.poincare_1d` has squared constant (b−a)²/2. Our `lean/AnalysisBase/Sobolev/BoxPoincare.lean:111` only gives (b−a)² after squaring at p=2, so is not an exact replacement. |
| `Analysis/SmoothCutoff.lean` | **in Mathlib** | `exists_contDiff_support_eq_eq_one_iff` plus `exists_compact_between` gives the requested compact topological support inside the open set (M4). |
| `Analysis/Translation.lean` | **in Mathlib** | `MeasureTheory.Lp.compMeasurePreservingₗᵢ` specialized to translation, with L² integral/AE wrappers (M5). |
| `Analysis/WeakCompactness.lean` | **in our library** | `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`, `lean/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean:381`, needs no separability. Use `reflexive_of_uniformConvexSpace` (:259) for Hilbert spaces; turn the norm bound into bounded range and use Riesz to convert dual evaluations to inner products. Norm wrappers can reuse `WeakConvergence.lean`; retain a small closed-subspace adapter if needed. |
| `Poincare/BoundedDomain.lean` | **port** | Euclidean H¹₀ inequality/coercivity; box, torus and cylinder results have different spaces/domains. |
| `Poincare/BoxSlice.lean` | **port** | Test-function slicing with the source graph/constant; not our C¹ product-coordinate box result. |
| `Poincare/Density.lean` | **port** | Pass the test inequality to the reviewed H¹₀ closure. |
| `Poincare/Domain.lean` | **port** | Tiny `Poincare.poincare_domain` averaging helper; merge with consumer. It assumes the directional estimates and is not an independent geometric theorem. |
| `Poincare/Geometry.lean` | **port** | Graph-coordinate identities and slice conversion. |
| `Poincare/GraphBounded.lean` | **port** | Vector-gradient graph/slab estimate and bounded-domain conclusion. |
| `Poincare/OneDim.lean` | **drop** | Three aliases of `Analysis/PoincareInequality.lean`, no new proof and no headline importer. |
| `Poincare/Slab.lean` | **port** | Directional slab inequality; no exact replacement verified. |
| `Sobolev/Basic.lean` | **port** | Coordinate H¹ graph, W¹,² and H¹₀. Reuse Mathlib test functions on open sets (M6); review the graph and closure. |
| `Sobolev/Coefficients.lean` | **port** | Measurable entrywise-bounded elliptic coefficient bundle and multiplication API. |
| `Sobolev/Graph.lean` | **port** | Vector-gradient graph, closed constraints, test closure and distribution bridge. Choose one canonical graph model. |
| `Sobolev/GraphEuclidean.lean` | **port** | Isometric bridges between the two graph models; retain as long as both occur. |
| `Sobolev/GraphHaar.lean` | **port** | Needed for the README's additive-Haar family. May be deferred if a later packet explicitly selects volume-only targets; Euclidean specialization alone does not delete this headline. |
| `Sobolev/GraphIsometry.lean` | **port** | Retain the coordinate/representation bridge required by current source closures. General-E public transport API may be dropped after specializing endpoints and checking consumers. |
| `Sobolev/GraphLattice.lean` | **port** | Positive-part/level-set gradient and compact-support-to-H¹₀ results. |
| `Sobolev/GraphLimits.lean` | **port** | Graph convergence/density wrappers; only bring across if a selected target needs them. |
| `Sobolev/H01Lattice.lean` | **port** | Coordinate truncation and weak maximum/zero-solution wrappers. |
| `Sobolev/WeakDeriv.lean` | **port** | Local-integrability/distribution derivative predicates; reuse Mathlib distribution primitives (M6). |
| `Sobolev/WeakDerivClassical.lean` | **port** | Continuous weak derivative implies classical derivative; convolution calculus alone is not this theorem. |
| `Sobolev/WeakDerivMulti.lean` | **port** | List/multi-index derivatives, order/sign and first-order bridges. |
| `Sobolev/Wkp.lean` | **port** | Open-domain derivative graph, completeness, finite/top-exponent norms. Fourier/Bessel spaces are not this definition. |
| `Sobolev/Wkp0.lean` | **port** | Hᵏ and norm closure of test graphs, including the precise closure meaning at ∞. |
| `Sobolev/WkpBridge.lean` | **port** | Reviewed first-order Hilbert/multi-index graph equivalence; explicitly selected bridge, not a table-root dependency. |

### Verification of positive Mathlib claims

Paths here are under `.lake/packages/mathlib/`.

| Ref | Verified declaration and source | Hypotheses and exact extent of reuse |
|---|---|---|
| M1 | `OrthonormalBasis.sum_sq_norm_inner_right`, `Mathlib/Analysis/InnerProductSpace/PiL2.lean:494`; `InnerProductSpace.toDual` | Parseval on the Riesz vector of a real functional gives `Analysis.norm_sq_dual_eq_sum`; source assumes a finite orthonormal basis, so the hypotheses match. |
| M2 | `MeasureTheory.Lp.instContinuousVAddDomAddAct`, generated by `@[to_additive]` on `Lp.instContinuousSMulDomMulAct`, `Mathlib/MeasureTheory/Function/LpSpace/DomAct/Continuous.lean:54` | Requires Fact(1≤p), Fact(p≠∞), continuous invariant action and locally finite/inner-regular measure. Finite-dimensional additive Haar space supplies these. |
| M3 | `HasCompactSupport.contDiff_convolution_left`, `Mathlib/Analysis/Calculus/ContDiff/Convolution.lean:428`; `HasCompactSupport.convolution`, `Mathlib/Analysis/Convolution.lean:569` | Smooth compact left factor plus locally integrable right factor and Haar invariance give smoothness; compact support of both gives support compactness. Source bumps supply these. Explicit radii/thickening and norm estimate still need wrappers. |
| M4 | `exists_contDiff_support_eq_eq_one_iff`, `Mathlib/Geometry/Manifold/PartitionOfUnity.lean:790` | Open s, closed t⊆s, finite-dimensional normed E. For compact K⊆open U, insert compact L with K⊆interior L⊆L⊆U and use s=interior L, t=K; closure of support stays in L. |
| M5 | `MeasureTheory.Lp.compMeasurePreservingₗᵢ`, `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean:666`; `MeasureTheory.L2.inner_def`, `Mathlib/MeasureTheory/Function/L2Space.lean:136` | Any measure-preserving map with p≥1; source takes p=2, real values and Lebesgue-preserving x↦x+h. Its `transL2` is exactly this specialization. |
| M6 | `TestFunction`, `Mathlib/Analysis/Distribution/TestFunction.lean`; `Distribution.ofFun`, `Distribution.lineDerivOp_apply_apply`, `Distribution.ofFun_injective`, `Mathlib/Analysis/Distribution/Distribution.lean:303,269,373` | TestFunction has smoothness, compact support and tsupport⊆Ω. Source proves the bridge for open Ω. Injectivity needs both functions locally integrable, finite-dimensional Borel domain and complete codomain, as the source uniqueness theorem does. This does not replace the whole weak-derivative API. |
| M7 | `MeasureTheory.memLp_indicator_iff_restrict`, `Mathlib/MeasureTheory/Function/LpSeminorm/Indicator.lean:154`, and `eLpNorm_indicator_eq_eLpNorm_restrict` (:38) | Require null-measurable set, weaker than source measurable-set premise. Supply norm/integrability for extension by zero; not the bundled map. |
| M8 | `IsCompactOperator.hasEigenvalue_or_mem_resolventSet`, `Mathlib/Analysis/Normed/Operator/Compact/FredholmAlternative.lean:165` | Compact operator on complete normed space, nonzero scalar; supplies the eigenvalue/resolvent dichotomy at 1, not all closed-range/adjoint/index clauses. |
| M9 | `ContinuousLinearMap.finite_dimensional_eigenspace` and `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`, `Mathlib/Analysis/InnerProductSpace/Spectrum.lean:462,443` | First needs compactness and nonzero eigenvalue, not symmetry. Second needs compactness and symmetry on a complete inner-product space. Source must prove its solution operator satisfies them. |
| M10 | `IsCoercive.continuousLinearEquivOfBilin`, `Mathlib/Analysis/InnerProductSpace/LaxMilgram.lean:106` | Bounded coercive real bilinear form on complete Hilbert space; no symmetry needed. Port the PDE coercivity/Gårding application, not Lax–Milgram. |
| M11 | `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`, `Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean:602` | C¹ compactly supported u, finite-dimensional codomain, finite p,p′≥0, p≥1, positive dimension and reciprocal Sobolev equality. Source weak-gradient/local-ball variants need mollification/cutoffs beyond this smooth core. |

Mathlib's `TemperedDistribution.MemSobolev`
(`Mathlib/Analysis/Distribution/Sobolev.lean:153`) and `BesselPotentialSpace`
(`Mathlib/Analysis/FunctionalSpaces/BesselPotentialSpace.lean`) use whole-space
Fourier/Bessel definitions. Their identification with this open-domain graph theory
has **not been verified**; they are not marked as replacements.

### Other general-looking source results

| Files / family | Classification | Scope |
|---|---|---|
| `Form/BilinearForm.lean` | **port**, Lax–Milgram core in Mathlib | M10 supplies abstract solvability and its `IsCoercive.existsUnique_apply_eq` adapter. Retain the additional graph Laplace form/coercivity (lines 49–121) and L² data functional/integral/norm bridge (181–209). |
| Other `Form/` files, including `Hneg.lean` and `HnegGraph.lean` | **port** | Coefficient/form/graph bridges and minimum-norm dual representation are additional. Prefer one canonical H⁻¹ representation; review its sign. |
| `Fredholm/CompactOperator.lean`, `GardingForm.lean`; other `Fredholm/` adapters | **port** | Reuse M8–M10; additions include closed range, adjoint orthogonality, compact adjoint, nullity equality, shifted form and PDE packaging. |
| `Spectrum/CompactSpectrum.lean`, `GardingSigma.lean` | **port** | Spectral finiteness away from zero, countability, exceptional shifts and resolvent bounds; no whole-file replacement verified. |
| `Spectrum/Spectrum.lean`, `Variational.lean`, `HigherEigenvalues.lean`, `EigenFamily.lean`, `Multiplicity.lean` | **port** | General Hilbert solution/Rayleigh/eigenfamily layers; use M9 and our weak compactness. Separate these from domain instances. |
| Remaining `Spectrum/` files and root `BoundedInstances.lean`, `DivFormInstances.lean`, `DivFormHaar.lean` | **port**, by selected target | Domain/ball/Poincaré/compact embedding and Haar adapters. Exact target selection can omit unneeded packaging. |
| `Embedding/Convolution.lean` | **port** | Probability-kernel Young bound, Lp mollifier convergence, inclusion maps; a pointwise convolution Hölder bound is not an Lp contraction theorem. |
| `Embedding/GagliardoNirenberg.lean` | **port** | Weak-gradient/localized extension of the smooth Mathlib core M11. |
| Other `Embedding/` files | **port**, by target | Chain rules, Morrey, domain/weak-gradient embeddings, ladder, critical noncompactness and representation bridges. Direct-method semilinear results belong in PDEBase; abstract minimization ingredients belong in FunctionalAnalysis. No verified whole-result replacements found. |
| All five `Campanato/` files | **port** | Hölder vocabulary exists in Mathlib; oscillation-decay representation and converse were not found there. |
| All 22 `Extension/` files | **port** | C¹ charts, reflection, shear, patching, operator and approximation. Smooth cutoffs/partitions and measure-preserving composition are ingredients, not a verified full extension theorem. |
| `Regularity/WeakLimit.lean` | **port** | `Regularity.tendsto_inner_of_dense_of_bounded` is general inner-product-space analysis; no exact replacement found. Keep this part general. |
| `Regularity/DifferenceQuotient.lean` | **port** | `Regularity.transLp` is a thin M5 instance at scalar p=2 with right-invariant measure; quotient/adjoint calculus remains. |
| Other `Regularity/` helpers and `Existence/` maximum-principle files | **port**, by target | Derivative/localization/elliptic and classical maximum-principle content is not supplied by the verified generic primitives. Unneeded local/boundary files remain deferred as section 2 specifies. |

These classifications are a source-level triage. Before a later port claims a
one-line replacement, it must typecheck the adapter and preserve the challenge's
hypotheses and conclusion. No adapter was compiled in this task.

## 4. Definitions for review

These are candidates for reviewed `Spec/` (or approved `Interface/` where an
implementation bridge must be exposed), with notes. This is a source-level
signature inventory; a later elaborated statement-dependency check must also catch
implicit instances and generated structure fields. It is not permission to
introduce all encodings as separate canonical definitions.

All names below have prefix `EllipticPdes.` unless explicitly qualified otherwise.
File paths and lines refer to the pinned source.

| Definitions / structures | Source | Meaning and review issue |
|---|---|---|
| `HasWeakLineDerivOn`, `HasWeakFDerivOn` | `Sobolev/WeakDeriv.lean:59,66` | Distributional derivatives on `Opens E`; include local integrability of function and derivative. The Fréchet predicate quantifies over directions. Keep the measure parameter for Haar targets. |
| `testFunctions` | `Sobolev/Graph.lean:175` | Smoothness **and** compact support **and** `tsupport φ ⊆ Ω`. Compact support alone does not impose boundary conditions. |
| `Sobolev.partialD`, `Sobolev.IsTestFn` | `Sobolev/Basic.lean:126,171` | Basis-direction `fderiv` and the same test-function support conditions. `partialD` is zero by totalization where differentiability fails; smooth tests are safe, arbitrary callers need differentiability hypotheses. |
| `H1Graph`, `H1Graph.fnL`, `H1Graph.gradL` | `Sobolev/Graph.lean:55,63,66` | Ambient WithLp 2 product of scalar/vector L² classes on μ restricted to Ω; not yet a Sobolev space. Coordinates are candidate function/gradient. |
| `H1Graph.constraintVec`, `H1Graph.W12`, `H1Graph.H01`, `H1Graph.embL2` | `Sobolev/Graph.lean:388,392,396,406` | W¹,² is an orthogonal complement of constraints; H¹₀ is closure of test graphs. Arbitrary sets/measures make formal sense but need open-domain/Haar integration-by-parts bridges for the usual interpretation. |
| `Sobolev.L2D`, `Sobolev.H1amb`, `Sobolev.W12`, `Sobolev.H01` | `Sobolev/Basic.lean:66,72,362,439` | Alternative d+1 coordinate L² graph with ℓ² norm. Choose one canonical model and retain proved equivalences to the other. |
| `Sobolev.MultiIdx`, `Sobolev.iterPartialD`, `Sobolev.HasWeakDerivList`, `Sobolev.HasWeakDeriv` | `Sobolev/WeakDerivMulti.lean:62,119,235,243` | Total order ≤k, iterated derivatives and (−1)^order integration-by-parts sign. Weak predicates include local integrability. Check list order/reversal and mixed-derivative symmetry bridges. |
| `Sobolev.WkpGraph`, `Sobolev.constraint`, `Sobolev.Wkp` | `Sobolev/Wkp.lean:61,96,114` | ℓᵖ product of derivative Lᵖ classes; intersection of kernels of continuous pairings. Fact(1≤p) permits ∞. ENNReal conjugate `(1-p⁻¹)⁻¹` supports both endpoints; avoid replacing it by finite real exponents. |
| `Sobolev.Hk`, `Sobolev.wkpTestGraphs`, `Sobolev.W0kp` | `Sobolev/Wkp0.lean:58,120,126` | Hᵏ is p=2; W₀ is the norm closure of tests. At ∞ this is the closure-defined space, not automatically every trace-zero Wᵏ,∞ function. |
| `Embedding.HasWeakGradOn`, `Embedding.gradCLM`, `Embedding.HasWeakDerivAlong` | `Embedding/WeakGradient.lean:61,72,215` | Bare integral identities: the predicates do **not** include integrability. Preserve the consumers' MemLp/local-integrability premises and the bridge to HasWeakFDerivOn. |
| `Regularity.HasWeakDeriv`, `Regularity.HasWeakDerivOn` | `Regularity/DiffQuotientBound.lean:51,59` | Whole-space/restricted L² formulations. L² typing supplies integrability, but tests on arbitrary sets can be vacuous. |
| `Regularity.HasIteratedWeakDerivOn`, `Regularity.IteratedL2Bound` | `Regularity/HigherWeakDeriv.lean:58,183` | Chosen list-indexed L² family; zeroth order is input. Entries beyond the stated order are unconstrained. |
| `DivForm.EllipticCoeff`, `DivForm.FullEllipticOp` | `Form/DivForm.lean:49,69` | Globally a.e. strongly measurable/bounded coefficients, positive ellipticity; principal field is operator-norm bounded. No symmetry assumed. Operator has transport drift b·∇u. |
| `Sobolev.EllipticCoeff`, `Sobolev.FullEllipticOp` | `Sobolev/Coefficients.lean:106`; `Existence/FullOp.lean:50` | Coordinate fields are measurable and bounded entrywise a.e.; operator-norm bounds differ by dimension factors. General→coordinate conversion in `Form/DivFormCoord.lean:62` requires extra measurability. |
| `DivForm.FullEllipticOp.form`, `.formOn`, `.gardingγ`; `Sobolev.FullEllipticOp.fullBilin`, `.gardingγ`, `.shiftedBilin` | `Form/DivForm.lean:273,277,281`; `Existence/FullOp.lean:110,122,155` | Review full form and shift together. Ellipticity is strictly positive, making division safe. Coordinate shift uses d·Bsup²/(2λ); operator version uses Bsup²/(2λ). |
| `Sobolev.HasTestPoincare` | `Existence/FullOp.lean:42` | Asserts the estimate for every test graph. Bounded-domain headlines must discharge this geometric premise. |
| `H1Graph.IsHnegRepr` | `Form/HnegGraph.lean:72` | Dual of the full graph-norm H¹₀, not the equivalent gradient-only norm; L² pairings are integrable. See sign finding below. |
| `GardingForm` | `Fredholm/GardingForm.lean:45` | General Hilbert V,L, bounded form and embedding, β>0, γ>0 and shifted coercivity. Compactness and injectivity are not fields; later theorems must request them where needed. |
| `GardingForm.solSpace`, `.solSpaceStar`, `.sigmaSet`; `Variational.solOp` | `Fredholm/GardingForm.lean:161,211`; `Spectrum/GardingSigma.lean:40`; `Spectrum/Spectrum.lean:62` | Kernel, adjoint kernel, exceptional shifts and coercive solution operator. Preserve adjoint/shift conventions. Variational is a namespace, not a structure. |
| `Variational.rayleighSphere`, `.rayleighValues`, `.principalEigenvalue`, `.rayleighValuesOn`, `.eigenvalueOn`, `.orthSubmodule` | `Spectrum/Variational.lean:78,82,87,211,216`; `Spectrum/HigherEigenvalues.lean:58` | Eigenvalues use sInf; establish nonempty constraints and bounded-below values before treating these as attained spectral minima. Review coordinate wrappers too if exposed. |
| `Regularity.IsLipCoeff`, `.IsC1Coeff`, `.IsC2Coeff`, `.IsCkCoeff`, `.HasWeakPartial`, `.IsWkInftyCoeff`, `.IsWkInfty`, `.IsWkInftyLower`, `.IsSmoothBdd` | `Regularity/CoeffLip.lean`; `CoeffC1.lean:42`; `CoeffC2.lean:39`; `CoeffCk.lean:73`; `CoeffWkInfty.lean:75,85`; `LowerOrderWkInfty.lean:56,165`; `SmoothBdd.lean:52` | Classical global derivative bounds differ from essential weak bounds. HasWeakPartial alone has no integrability fields; coefficient bundles supply measurability/essential boundedness at the relevant orders. IsSmoothBdd includes order zero. |
| `Regularity.PrincipalOn`, `.SmoothOpOn`, `.C1OpOn` | `Regularity/Localise/LocalOp.lean:62,200`; `Localise/FiniteOrder.lean:58` | Local alternatives with no off-domain coefficient conditions. Needed if targets should have local rather than globally bounded smooth coefficients. |
| `Regularity.diffQuotAlong`, `.diffQuot` | `Regularity/DifferenceQuotient.lean:81,141` | h⁻¹ times translation difference, explicitly zero at h=0. Nonzero-step hypotheses must remain in theorems interpreting quotients. |
| `Classical.traceHessian`, `.nondivOperator`, `.IsUniformlyElliptic`, `.nondivOp` | `Existence/ClassicalMaximum.lean:160,224,323,697` | Sign is −tr(A D²u)+Du(b)+cu. Classical ellipticity includes pointwise symmetry/coercivity, unlike the divergence bundle. Open domain and C² hypotheses make fderiv meaningful. |
| `Campanato.Haar.ballAverage`, `.CampanatoOn`, `.campanatoLimit` | `Campanato/Basic.lean:87,94`; `Telescope.lean:184` | Oscillation inequality itself has no MemLp field. Characterization adds L² and positive radii; averages need finite positive ball measure. Headline is on an inner ball, with 5ρ≤R, not arbitrary global Ω. |
| `Embedding.morreyExponent`, `.RungBound`, `.IsSobolevRung`, `.FamilyBound` | `Embedding/WeakGradient.lean:362`; `GagliardoNirenberg.lean:223`; `SobolevLadder.lean:174,182` | Reciprocal/subcritical exponent conditions matter; Real.toNNReal clips the Morrey exponent, so positivity does not follow from the definition alone. |
| `Extension.SobolevPair`, `.pairNorm`, `.C1Chart`, `.C1Chart.Fits`, `.HasC1Boundary`, `.BoundaryPartition` | `Extension/Basic.lean:57,61`; `C1Boundary.lean:321,346,381`; `PartitionOfUnity.lean:80` | Raw function/gradient pairs are not quotient classes. C¹ boundary is stronger than Lipschitz; the predicate alone does not assert openness/boundedness, which extension theorems add. |
| `Extension.aboveGraph`, `.IndepCoord`, `.chartExt`, `.chartExtGrad`, `.extLinear` | `Extension/BoundaryChart.lean:70,189,195`; `Shear.lean:185`; `LinearOperator.lean:55` | Appear in headline types; defining geometry and transformation must be accessible through reviewed Spec/interface. Patching proofs remain implementation. |

If exposed in challenges, also move `Regularity.InteriorRegularityAt`
(`HigherInterior.lean:80`), `Regularity.IsLocalWeakSolution`
(`Local/WeakSolution.lean:265`) and `Regularity.LocalWeakSol`
(`Localise/Datum.lean:148`) into the reviewed signature layer. Do not add a new
solution predicate just to duplicate headlines that already state the weak equation.

### Fidelity findings that affect target selection

- **Support and openness:** HasCompactSupport does not imply tsupport⊆Ω. Keep both
  conditions. A positive-measure set with empty interior can have only the zero
  smooth supported test, making a test-closure H¹₀ trivial. State PDE targets on
  open domains and retain nonempty/positive-dimension assumptions where used.
- **Integrability:** the distribution predicates and Lp graph encodings protect
  against totalized integrals; the bare weak-gradient/weak-partial and Campanato
  predicates do not. A raw integral identity cannot by itself certify a weak
  derivative. No claim is made that the source's complete theorem hypotheses are
  vacuous; the risk is losing those hypotheses when extracting definitions.
- **Endpoints:** Wkp includes p=∞. Its top norm is a product supremum, equivalent
  to the sum norm, not definitionally the same norm. W₀ at ∞ remains a norm closure.
  Translation continuity and `Extension.exists_smooth_tendsto_of_hasWeakGradOn`
  (`GlobalApproximation.lean:94`) use finite exponents; do not extend density to ∞.
- **H⁻¹ sign:** `H1Graph.IsHnegRepr` and `hneg_characterization`
  (`HnegGraph.lean:72,132`) use f(v)=∫f₀v **−** ∫⟨F,∇v⟩. In the standard
  distribution convention this is f₀ **+ div F**. README/docstring say f₀−div F.
  Existential representation and norm survive F↦−F, but the reviewed definition,
  theorem and prose must choose the same convention. This is a source/prose
  finding, not a formal refutation.
- **Drift:** `FullEllipticOp` represents −div(A∇u)+b·∇u+cu, as seen directly in
  `Form/DivForm.lean:268` and `Existence/FullOp.lean:97`. Conservative
  Fokker–Planck drift −div(bu) needs an adjoint or a justified reformulation,
  potentially with extra regularity. The port plan's direct identification is
  too quick.
- **Existence/spectrum:** unshifted c≥0 existence also assumes b=0 a.e.
  (`Existence/DivFormExistence.lean:42`, `Existence/Garding.lean:258`).
  Gårding, shifted existence and Fredholm allow drift. The bounded-domain
  symmetric spectral theorem additionally requests symmetry a.e., b=0 a.e. and
  c≥0 (`DivFormInstances.lean:103`); do not advertise it for every drift operator.
- **Regularity:** the generic `DivForm.FullEllipticOp.interior_smooth`
  (`Regularity/InteriorSmoothGeneral.lean:106`) needs globally IsSmoothBdd
  coefficients and a compactly supported globally smooth datum representative.
  Local-data variants need the Local/Localise files, several of which no README
  table root imports.
- **Defaults:** retain smoothness for derivatives, integrability for integrals,
  h≠0 for quotients, positive ellipticity/radii/exponents for divisions, and
  nonempty/bounded constraints for Rayleigh infima. These are distinct proof
  obligations, not consequences of well-typed total functions.

## 5. Coordinate-free layer

Spatial E and the Hilbert spaces of functions play different roles. The approved
specialization is of **spatial E**, not of H¹₀/L² or the abstract V,L parameters.

| Source layer | Existing setting | Port decision |
|---|---|---|
| WeakDeriv/Graph, Slab/GraphBounded, DivForm/HnegGraph, DivForm existence/Fredholm/spectrum, RellichGeneral/Haar and root DivForm adapters | Finite-dimensional real inner-product E; some weak-derivative preliminaries only need normed E and Banach-valued F | Specialize space to `EuclideanSpace ℝ (Fin d)`. All selected Euclidean-domain targets survive. Keep the measure parameter for the explicitly listed additive-Haar family. |
| `Regularity/InteriorSmoothGeneral.lean`, `SmoothBdd.lean` | Finite-dimensional inner-product E, transported via `(stdOrthonormalBasis ℝ E).repr` | Specialize spatial E; preserve the stronger coefficient/data hypotheses. |
| ClassicalMaximum, StrongMaximum, StrongMaximumCorollaries, AprioriBound, Harmonic | General finite-dimensional inner-product E, followed by coordinate wrappers | Specialize; no requested Euclidean maximum-principle target loses mathematical scope. Keep non-divergence symmetry separate from divergence ellipticity. |
| Campanato, Morrey, RayIntegral, WeakSobolev, WeakDerivChain | Finite-dimensional normed E with Haar measure; some results are Banach-valued | Specialize E and retain target-space generality where used. The README's blanket description of embedding work as coordinate-only misses these general results. |
| Extension/HalfSpace, Shear, Cutoff and tangential chart geometry | Some helpers use general normed E or linear functionals | Specialization suffices for Euclidean C¹ extension; keep only consumed geometry adapters. |
| CompactOperator, GardingForm, CompactSpectrum, GardingSigma; abstract portions of Spectrum/Variational/HigherEigenvalues/EigenFamily/Multiplicity | General normed or Hilbert spaces; compact spectral primitives may allow real/complex scalars | Keep general in `AnalysisBase/FunctionalAnalysis`, with real scalars sufficient for current PDE applications. These spaces are infinite-dimensional even when spatial E is finite-dimensional. |
| `Analysis/DirectMethodForm.lean`, `WeakCompactness.lean`, abstract Lq Euler–Lagrange | Hilbert domain, general normed constraint range / measure space | Keep the functional-analysis setting general and reuse our weak compactness. |
| `Regularity.tendsto_inner_of_dense_of_bounded` | Any real inner-product space, no completeness needed | Keep general; it is applied to L². |
| Translation/Lp primitives and DifferenceQuotient preliminaries | General measure/invariant action, scalar or vector Lp | General primitive may remain when reused; specialize geometric derivative statements. |

`H1Graph.h01Equiv` and `H1Graph.w12Equiv`
(`Sobolev/GraphEuclidean.lean:322,327`) already connect vector and coordinate
graphs. Euclidean specialization does not remove the need for these bridges while
both encodings remain in proofs. General-space transport APIs can shrink after
their consumers are rewritten, not before.

Preserve positive dimension when expressed as `Nontrivial E`, `0 < d`, or
`d = n+1`. Restricting to Euclidean space loses general abstract spatial
presentation, but no requested Euclidean target; restricting V,L in GardingForm or
Variational to finite-dimensional Euclidean spaces would lose the intended PDE
applications. Haar variants can also be stated on Euclidean space and need not be
dropped with general E.

## 6. Files over 1,000 lines

**None.** All 214 library files are at most 990 physical lines; no other Lean
file in the pinned source repository exceeds 1,000 either. In particular,
`Analysis/FrechetKolmogorov.lean` has 780, not approximately 1,000.

Preventive splits are still useful because attribution, adapters and explicit
parameters may push near-limit files over the project's guideline:

| File | Counted lines | Suggested split (source ranges, not independent output sizes) |
|---|---:|---|
| `Existence/ClassicalMaximum.lean` | 990 | Hessian/operator/ellipticity helpers through 399; topology/matrix tools 404–467; abstract maximum/comparison 469–676; coordinate bridges/corollaries 678–990. |
| `Embedding/Morrey.lean` | 910 | Kernel/smooth estimates through 473; dense-limit/mollification and weak Fréchet theory 474–658; coordinate lemmas/Morrey 659–910. |
| `Regularity/DiffQuotientBound.lean` | 820 | Smooth quotient bound through 253; strong convergence 254–486; weak compactness/converse 487–591; weak-derivative forward estimate 592–820. |

Also split mixed abstract/PDE files in Spectrum and the Rellich/Fredholm wrappers
even though they are under the limit. Their dependency direction matters more
than their length. Repeated headers/imports will add lines, so these ranges do not
sum to a forecast of final file sizes.

## 7. Revised packets and queued work

### Packet scope and accounting

Use **30 smaller packets**: two statements-only packets and 28 proof/reference
groups. IDs below identify exact files through Appendix A. The 28 latter groups
partition **214 files / 48,970 source lines** exactly once. This is source ownership,
not a proposal to copy the entire source: apply section 3's replacements, and omit
reference-only/optional files without a selected consumer.

“Source lines” counts whole input containers. The two Spec rows overlap proof
inputs and **must not be added** to the 48,970 total; they extract definitions and
signatures, rather than importing the proof-heavy source files. “Lean output” is
an **estimate**, excluding notes/challenges, based on expected retained proofs and
adapters. It is not a measured port, time promise, or proof that the new imports
compile. Notes, independent challenges, provenance headers, NOTICE/port-log rows
and required statement/definition reviews are part of each future packet.

Dependencies describe proposed output after the explicit extractions below.
Phase numbers are content labels, **not a topological execution order**.
Each future packet needs a concrete target list and file allow-list; internal
proofs may be split into multiple destination files under about 1,000 lines.

| Packet / phase | Assigned source files | Counted source lines | Headline results / deliverables | Dependencies | Estimated Lean output |
|---|---|---:|---|---|---:|
| **1A SPEC-DOMAIN** | F052, F132, F138, F184, F186, F193, F195–F198 | 4,077 | Reviewed tests, weak derivatives, graph/W¹,²/H¹₀/Wᵏ,ᵖ/W₀; signatures for G01–G05, G15, R01–R03, R83, R85–R88 | Mathlib; owner definition review | 300–600 |
| **1B SPEC-OPERATORS** | F060, F090, F097, F103, F185 | 1,138 | Coefficients, drift/form convention, H⁻¹ sign, GardingForm | 1A; owner definition review | 200–400 |
| **2A GRAPH-WEAK-DERIV** | F013, F184, F186–F187, F191, F193 | 2,082 | G02–G03, R85–R86; graph equivalence/completeness | 1A | 1,200–1,700 |
| **2B HIGHER-SOBOLEV** | F138, F195–F198 | 1,339 | R01–R03; derivative families and first-order bridges | 2A; predicates extracted in 1A | 800–1,100 |
| **2C POINCARE-DOMAIN** | F007, F012, F014, F104–F111 | 1,125 | G04; test/graph Poincaré for forms | 2A; existing translation API | 500–800 |
| **2D RELLICH-H01-HAAR** | F003–F005, F188–F189, F208–F210 | 1,727 | G05, R88; Haar compact embedding | 2A, 2C; our Kolmogorov–Riesz | 500–900 |
| **3A FORMS-EXISTENCE-HNEG** | F056, F059–F061, F089–F097, F185 | 2,705 | G06–G07, G14; R04–R05, R87 | 1B, 2A, 2C; 2D for isometry-adapter slice; Mathlib Lax–Milgram | 1,500–2,100 |
| **4A FREDHOLM-RESOLVENT-SPECTRAL** | F016, F022–F023, F098–F103, F200–F201, F203, F212–F213 | 2,451 | G08–G12 abstract/PDE Fredholm and spectral parts; R06–R11, R89; seven Haar wrappers | 2D, 3A | 1,500–2,000 |
| **4B VARIATIONAL-EIGENFAMILY** | F002, F015, F202, F204–F205, F214 | 1,568 | G11 variational part; R23, R27–R29, R31–R32 | 2D, 3A; our weak compactness | 800–1,200 |
| **5A CHAIN-LATTICE-BASE-MAXIMUM** | F024, F050–F051, F057, F190 | 1,437 | G18 chain rule; R55–R58, R84; graph truncation and DivForm maximum | 2A, 2C, 3A, **7A** | 900–1,200 |
| **5B TRANSPORT-WEAK-MAXIMUM** | F058, F065–F066, F192 | 1,263 | R59–R64; coordinate truncation/uniqueness and transport maximum | 5A, **7C embedding slice, 8C density slice** | 800–1,100 |
| **5C CLASSICAL-MAXIMUM-APRIORI** | F054–F055 | 1,269 | G16 weak/comparison part; R65–R71, R75, R81 | 2A; classical operator Spec review | 800–1,100 |
| **5D HOPF-STRONG-HARMONIC** | F062–F064 | 1,386 | G16 Hopf part; R72–R74, R76–R80, R82 | 5C | 900–1,200 |
| **6A DIFFERENCE-QUOTIENTS** | F130, F132–F133, F181, F183 | 1,544 | G15, R83; quotient bounds, uniqueness/weak convergence | 2A, 2C; used 2D adapters | 900–1,200 |
| **6B COEFFICIENTS-CACCIOPPOLI** | F116, F118–F122, F124, F143, F175–F176 | 2,071 | Regularity coefficient bundles, Caccioppoli, quotient admissibility | 3A, 6A; regularity Spec review | 1,300–1,700 |
| **6C INTERIOR-H2** | F139–F142 | 1,270 | R12 interior H² | 6B | 800–1,000 |
| **6D ITERATED-LEIBNIZ-CALCULUS** | F134–F136, F150–F154, F170–F172, F180, F182 | 2,472 | Iterated estimates, Leibniz/mollification, differentiated equation, dense tests | 2B, 6B, 6C | 1,500–2,000 |
| **6E HIGHER-INTERIOR** | F125–F129, F131, F137, F164–F165 | 2,075 | R13 higher interior regularity | 6D | 1,300–1,700 |
| **6F SMOOTH-HOLDER-CLASSICAL** | F039, F049, F117, F144–F149, F166–F167, F169, F174, F177–F178 | 2,738 | G13, R14–R19; smooth/finite-order Hölder representatives and pointwise equation | 4A, 6E, **7B, 7D, 8C** for current F174 import | 1,700–2,200 |
| **6G LOCAL-DATA-REFINEMENTS** | F123, F155–F163, F168, F173, F179 | 2,709 | Optional local-data/coefficient variants; no extra literal README row | 5B, 6F, 8C; local Spec review | 1,600–2,200 if selected |
| **7A MOLLIFICATION-WEAK-CALCULUS** | F008, F011, F027, F052–F053, F194 | 1,468 | G01; G18 mollifier/Young/weak Sobolev; R34 | 2A; verified Mathlib overlap | 700–1,100 |
| **7B MORREY-GNS** | F034, F040–F041 | 1,806 | G18 Morrey; R90; cutoff/rung estimates | 7A; Mathlib smooth GNS | 1,000–1,400 |
| **7C H01-EMBEDDING-DIRECT-METHOD** | F001, F006, F009–F010, F028–F029, F035–F036, F042, F047–F048, F199 | 2,535 | R20–R22, R24–R26, R30; critical noncompactness | 2D, 3A, 4B, 7B; split early embedding slice | 1,500–2,000 |
| **7D SOBOLEV-HOLDER-LADDERS** | F025, F037–F038, F043, F045–F046 | 1,078 | R96–R99; derivative-compatible smooth/Hölder ladder | 7A, 7B | 700–900 |
| **7E CAMPANATO** | F017–F021 | 1,070 | G17; converse only if selected | Mathlib; Campanato Spec review | 600–900 |
| **7F DOMAIN-LADDERS-HOLDER** | F030–F032, F044 | 631 | R92–R95 | 7D, **8C** | 400–550 |
| **8A EXTENSION-MOTIONS-REFLECTION** | F068, F071–F072, F074, F077, F080, F084–F088 | 1,982 | R33, R35–R36, R40; half-space/shear/reflection | 7A, 7B; pair/geometry Spec review | 1,200–1,600 |
| **8B EXTENSION-CHARTS-PATCHING** | F067, F069–F070, F079, F082–F083 | 1,832 | R37–R39, R41–R44 | 8A; C¹-boundary Spec review | 1,100–1,500 |
| **8C EXTENSION-OPERATOR-DENSITY-COMPACTNESS** | F026, F033, F073, F075–F076, F078, F081, F206–F207, F211 | 2,505 | R45–R54, **R91**; operator, domain GNS, density, W¹,² Rellich and mean-zero/ball Poincaré | 8B, 2D, 5A, 6B, 7B, 7C embedding slice | 1,500–2,100 |
| **8D BOUNDARY-TANGENTIAL-FOUNDATIONS** | F112–F115 | 832 | Deferred half-ball, tangential quotient, weak quotient rule; **not boundary H²** | 6A, 6B, 6D | 500–700 if selected |

### Required extractions and scheduling changes

1. **Extract weak interfaces before proofs.** Move the L² weak predicates from
   F132:51–64 into 1A. F138's 245 lines define iterated families/bounds and
   elementary calculus; its import of Interior is broader than its proof use
   (the H² theorem appears only in explanatory text). Narrowing that import lets
   it live in 2B. F195:402–440 is then an elementary family bridge. This removes
   the artificial higher-Sobolev→H² dependency without weakening a statement.
2. **Separate compact embedding from its PDE wrappers.** In F208,
   `Sobolev.embL2_isCompact` at line 207 precedes Fredholm/spectral wrappers
   beginning around line 237. Allocate the whole source once to 2D for accounting,
   but deliver those later wrappers with 4A. Keep only an embedding interface in
   the compactness proof.
3. **Separate Poincaré geometry from forms.** F108 imports F089, but its needed
   test-coordinate L² identities are available from basic graph/Mathlib facts.
   Extract that small dependency before scheduling 2C→3A. This is a source-level
   factoring recommendation, not a compiled import deletion.
4. **Run 7A/7B before their consumers.** Mollification/weak calculus supplies
   5A; Morrey/GNS supplies H¹₀ embeddings and extension. Split F035–F036 out of
   7C as an early execution slice for transport maximum and extension. Direct
   method, ball eigenpair and critical noncompactness can follow later.
5. **Account for extension in coordinate weak maximum.** F065
   (`Existence/WeakMaximum.lean`) imports F075 (`Extension/GlobalApproximation.lean`);
   F192 imports F065, and F066 imports the coordinate lattice layer. Hence 5B's
   literal source path waits for 8C density. Earlier delivery would require an
   explicitly scoped replacement density/graph bridge; this probe has not
   proved one. It is not sufficient to schedule only Sobolev embeddings first.
6. **Run 7D before higher smooth/Hölder outputs.** F144/F146 use ladder and
   classical-derivative compatibility. Current F174 imports also reach the
   extension slice, so 6F cannot be advertised as entirely extension-independent
   without a later checked import/proof reduction.
7. **Keep domain GNS with extension/density.** F033 is in 8C even though its
   subject belongs to phase 7: operator F081 → domain GNS F033 → approximation
   F075 → graph extension → W¹,² Rellich/Poincaré. Moving F033 into a packet
   scheduled after all of 8C would create an artificial packet cycle. F026
   (gradient zero⇒constant) likewise stays with its mean-zero Poincaré consumer.
   Approximation F075 also imports F051's weak-gradient uniqueness, so 8C
   depends on 5A; the reverse dependency occurs only for the later 5B packet.
8. **Retain Haar targets and stage later definitions.** F188/F210 stay in 2D,
   F022 in 4A. Spatial Euclidean specialization is compatible with arbitrary
   additive Haar μ. Regularity/chart/Campanato public definitions must be extracted
   and reviewed when their packets are selected, not silently inherited from
   implementation modules. The future Spec permissions must reflect that work.

A useful first wave is 1A/1B → 2A → 2C and the early forms/existence slice of
3A, with 2D then 4A for Fredholm. The F094 isometry-adapter slice of 3A waits
for F189 in 2D; it need not hold up early forms/existence.
2B can proceed after its interfaces are extracted. Classical maximum 5C/5D can
run independently of extension. The later full source coverage needs the early
7A/7B, 6A/6B and embedding slices, then 8A–8C before 5B and some 6F adapters.
Thus **only boundary foundations 8D can uniformly remain last** while retaining
all named headline deliverables. If the immediate target is existence/Fredholm,
defer the dependent maximum/smooth/domain-embedding targets rather than pretending
that their current file closures avoid extension.

### Reference-only and deferred allocation

- F004 is input for adapting our Kolmogorov–Riesz, not a second implementation;
  F006/F008/F015 and other verified overlaps become adapters.
- F016, F059, F096, F110, F191 and F046 are reference-only unless an actual
  consumer needs their wrappers. All other files outside the literal headline
  union are likewise conditional; section 2 gives the exact list.
- F019 supplies the Campanato converse. The README's named G17 theorem alone
  gives the forward direction; choose the converse explicitly if promising an iff.
- 6G supplies genuinely local coefficient/data versions beyond the literal
  README table roots. Select it when targets need those stronger locality statements.
- 8D supplies boundary tangential foundations. **The source does not prove the
  boundary H² headline estimate or Schauder estimates.** Do not assign a “port
  boundary H²” completion target to that packet.
- Record source provenance as `port: EllipticPDE/<path>@0ccb4cf` in future task
  records; keep source attribution and modification notices as required by the
  project. No such records or Lean files are edited by this probe.


### Disposition of the eight queued packets

These are recommendations from reading each `delegated/<ID>/TASK.md`, not edits
to task state, permission to change their contracts, or claims they are completed.

| Existing packet | Disposition | Reason / residual deliverable |
|---|---|---|
| ELLIPTIC-PLAN | **Keep, narrow** | It targets torus elliptic theory. Reuse abstract Gårding/Fredholm after the port, but periodic Sobolev spaces, mean-zero issues and torus operators are not bounded-domain Dirichlet theory. |
| ELLIPTIC-WEAK-MAXIMUM-PRINCIPLE | **Replace with phase-5 classical maximum port** | Despite its name the queued targets are classical matrix/Euclidean maximum/minimum/uniqueness theorems, supplied by `Existence/ClassicalMaximum.lean`. Preserve its C², closure continuity, ellipticity, coefficient and dimension requirements in statement review. |
| C1-MORREY-POINCARE-BALL | **Replace overlapping proof work; keep explicit residual packets** | Source `oscillation_le_potential_convex` bounds norm(u(x)−average u), while queued target is average norm(u(x)−u(y)); these are different. Source smooth estimate assumes C∞, not just C¹ near the ball. Whole-space supremum adapters remain. `Sobolev.poincare_ball` is p=2, while the queue requests every finite p≥1. Do not mark the entire packet superseded. |
| C1-SOBOLEV-INEQUALITIES | **Keep as Mathlib restatements/derivations** | Its task already uses `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`, `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_le`, `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one` and our Lyapunov. Phase 7 supplies weak-space extensions; do not port a duplicate smooth GNS proof. Check the all-p bounded-support Poincaré target separately. |
| SOBOLEV-PORT-PLAN | **Keep, narrow to gaps/bridges after Spec** | Brezis Chapter 9 coverage, sibling sources, torus/cylinder and GR compatibility remain. Remove competing-definition and already-covered proof planning, not the residual inventory. |
| HOLDER-PLAN | **Keep, narrow** | Torus/parabolic C^{k,α}, norms, interpolation and Ascoli/compact embeddings exceed Euclidean HolderOnWith/Campanato coverage. |
| LIPSCHITZ-DOMAIN-PLAN | **Keep** | C¹ extension is one input, not Lipschitz-domain predicates, surface measure, normal, Gauss–Green, Sobolev/BV traces, zero-trace equivalence or GR collars. |
| SOBOLEV-LINES | **Keep** | ACL representatives and almost-everywhere coordinate-line slicing for all finite p≥1 are not supplied by smooth slices or continuous-weak-gradient⇒classical derivative. No matching source theorem was found. Depend on the reviewed weak derivative. |

The original eight tasks should be rewritten only by a later authorized queue
maintenance task. No queue metadata, challenge, Spec, review record or source
file was changed here.

## Appendix A. Complete source inventory and build states

Paths are relative to the pinned source's `lean/EllipticPdes/`. “Skipped” means
absent from successful/failed build entries and has a failed transitive import;
it is not a successful module with zero errors. B = built, F = failed, S = skipped.

| ID | File | Lines | State | Direct EllipticPdes imports |
|---|---|---:|---|---|
| F001 | `Analysis/Dilation.lean` | 106 | B | F184 |
| F002 | `Analysis/DirectMethodForm.lean` | 181 | B | F015 |
| F003 | `Analysis/EuclideanFunctionalNorm.lean` | 51 | B | ∅ |
| F004 | `Analysis/FrechetKolmogorov.lean` | 780 | F | F007, F012, F014 |
| F005 | `Analysis/LpExtendByZero.lean` | 95 | F | ∅ |
| F006 | `Analysis/LpInterpolation.lean` | 131 | B | ∅ |
| F007 | `Analysis/LpTranslation.lean` | 203 | B | F012 |
| F008 | `Analysis/LpTranslationContinuity.lean` | 83 | B | ∅ |
| F009 | `Analysis/LqDerivative.lean` | 155 | B | ∅ |
| F010 | `Analysis/LqEulerLagrange.lean` | 229 | F | F009 |
| F011 | `Analysis/Mollifier.lean` | 131 | B | ∅ |
| F012 | `Analysis/PoincareInequality.lean` | 172 | B | F184 |
| F013 | `Analysis/SmoothCutoff.lean` | 45 | B | ∅ |
| F014 | `Analysis/Translation.lean` | 80 | B | F184 |
| F015 | `Analysis/WeakCompactness.lean` | 228 | B | ∅ |
| F016 | `BoundedInstances.lean` | 71 | S | F099, F208, F213 |
| F017 | `Campanato/Basic.lean` | 139 | B | ∅ |
| F018 | `Campanato/Compare.lean` | 234 | B | F017 |
| F019 | `Campanato/Converse.lean` | 214 | B | F020 |
| F020 | `Campanato/Holder.lean` | 225 | B | F021 |
| F021 | `Campanato/Telescope.lean` | 258 | B | F018 |
| F022 | `DivFormHaar.lean` | 115 | S | F056, F109, F201, F210 |
| F023 | `DivFormInstances.lean` | 115 | S | F056, F109, F201, F209 |
| F024 | `Embedding/ChainRule.lean` | 175 | S | F050–F051 |
| F025 | `Embedding/ClassicalDeriv.lean` | 54 | B | F052, F194 |
| F026 | `Embedding/ConstOfGradZero.lean` | 242 | S | F003, F040 |
| F027 | `Embedding/Convolution.lean` | 464 | B | F011 |
| F028 | `Embedding/DirectMethod.lean` | 147 | S | F002, F010, F015, F042, F047 |
| F029 | `Embedding/DirichletSemilinear.lean` | 144 | S | F002, F028, F104 |
| F030 | `Embedding/DomainHolder.lean` | 184 | S | F031 |
| F031 | `Embedding/DomainLadder.lean` | 86 | S | F033, F045 |
| F032 | `Embedding/DomainSmooth.lean` | 93 | S | F025, F030, F043 |
| F033 | `Embedding/DomainSobolev.lean` | 157 | S | F081 |
| F034 | `Embedding/GagliardoNirenberg.lean` | 312 | S | F027, F040, F053 |
| F035 | `Embedding/H01Sobolev.lean` | 319 | S | F040, F184 |
| F036 | `Embedding/H01SobolevTwo.lean` | 109 | S | F035 |
| F037 | `Embedding/HolderGeneral.lean` | 158 | S | F038, F045 |
| F038 | `Embedding/HolderOfGradClosed.lean` | 161 | S | F025, F043, F045 |
| F039 | `Embedding/InteriorHolder.lean` | 281 | S | F034, F049 |
| F040 | `Embedding/Morrey.lean` | 910 | S | F027, F041, F194 |
| F041 | `Embedding/RayIntegral.lean` | 584 | F | F052 |
| F042 | `Embedding/RellichLq.lean` | 279 | S | F006, F035, F208 |
| F043 | `Embedding/SmoothOfGradClosed.lean` | 115 | S | F025, F045 |
| F044 | `Embedding/SobolevEmbedding.lean` | 268 | S | F032, F037 |
| F045 | `Embedding/SobolevLadder.lean` | 435 | S | F034 |
| F046 | `Embedding/SobolevLadderCompactSupport.lean` | 155 | S | F045 |
| F047 | `Embedding/SobolevSharp.lean` | 417 | S | F001, F035 |
| F048 | `Embedding/SobolevSolution.lean` | 93 | S | F035, F061 |
| F049 | `Embedding/WeakDerivBridge.lean` | 120 | S | F052, F124, F142 |
| F050 | `Embedding/WeakDerivChain.lean` | 590 | B | F027, F194 |
| F051 | `Embedding/WeakGradUnique.lean` | 73 | F | F052 |
| F052 | `Embedding/WeakGradient.lean` | 372 | B | F184, F193 |
| F053 | `Embedding/WeakSobolev.lean` | 188 | F | F013, F027, F194 |
| F054 | `Existence/AprioriBound.lean` | 279 | S | F055 |
| F055 | `Existence/ClassicalMaximum.lean` | 990 | F | F184 |
| F056 | `Existence/DivFormExistence.lean` | 67 | B | F093, F109 |
| F057 | `Existence/DivFormMaximum.lean` | 240 | B | F050, F090, F109, F190 |
| F058 | `Existence/DivFormMaximumTransport.lean` | 759 | S | F035–F036, F057, F187, F189–F190 |
| F059 | `Existence/Existence.lean` | 97 | B | F089, F105 |
| F060 | `Existence/FullOp.lean` | 167 | B | F095 |
| F061 | `Existence/Garding.lean` | 299 | B | F056, F060, F092–F093, F095, F104–F105 |
| F062 | `Existence/Harmonic.lean` | 277 | S | F064 |
| F063 | `Existence/StrongMaximum.lean` | 673 | S | F055 |
| F064 | `Existence/StrongMaximumCorollaries.lean` | 436 | S | F063 |
| F065 | `Existence/WeakMaximum.lean` | 210 | S | F024, F057, F061, F075, F092, F104 |
| F066 | `Existence/WeakMaximumTransport.lean` | 108 | S | F058, F065, F192 |
| F067 | `Extension/BallChart.lean` | 200 | S | F070 |
| F068 | `Extension/Basic.lean` | 178 | B | F052 |
| F069 | `Extension/BoundaryChart.lean` | 333 | S | F074, F086 |
| F070 | `Extension/C1Boundary.lean` | 457 | S | F069 |
| F071 | `Extension/C1Test.lean` | 104 | F | F011, F027, F068, F184 |
| F072 | `Extension/Cutoff.lean` | 142 | B | F068 |
| F073 | `Extension/Descent.lean` | 106 | B | ∅ |
| F074 | `Extension/EvenReflection.lean` | 295 | S | F077 |
| F075 | `Extension/GlobalApproximation.lean` | 218 | S | F033, F040, F051, F081 |
| F076 | `Extension/GraphOperator.lean` | 321 | S | F035, F073, F075, F078 |
| F077 | `Extension/HalfSpace.lean` | 286 | S | F034, F068, F072, F084 |
| F078 | `Extension/LinearOperator.lean` | 126 | S | F081 |
| F079 | `Extension/LocalExtension.lean` | 389 | S | F069, F080, F082–F083 |
| F080 | `Extension/Motion.lean` | 146 | B | F068 |
| F081 | `Extension/Operator.lean` | 395 | S | F079 |
| F082 | `Extension/PartitionOfUnity.lean` | 140 | S | F070 |
| F083 | `Extension/Patch.lean` | 313 | S | F034, F068 |
| F084 | `Extension/Reflect.lean` | 160 | B | F068 |
| F085 | `Extension/Shear.lean` | 269 | S | F071 |
| F086 | `Extension/ShearWeakGrad.lean` | 225 | S | F034, F085 |
| F087 | `Extension/ShiftMollify.lean` | 103 | B | F008, F027, F088 |
| F088 | `Extension/Translate.lean` | 74 | B | F068, F084 |
| F089 | `Form/BilinearForm.lean` | 209 | B | F106 |
| F090 | `Form/DivForm.lean` | 392 | B | F186 |
| F091 | `Form/DivFormCoord.lean` | 141 | B | F092 |
| F092 | `Form/DivFormEuclidean.lean` | 256 | B | F060, F090, F095, F187 |
| F093 | `Form/DivFormGarding.lean` | 173 | B | F089–F090 |
| F094 | `Form/DivFormIsometry.lean` | 222 | B | F090, F189 |
| F095 | `Form/GeneralForm.lean` | 178 | B | F106, F185 |
| F096 | `Form/Hneg.lean` | 208 | B | F089 |
| F097 | `Form/HnegGraph.lean` | 146 | B | F186 |
| F098 | `Fredholm/CompactOperator.lean` | 415 | B | ∅ |
| F099 | `Fredholm/Compactness.lean` | 102 | B | F102 |
| F100 | `Fredholm/DivForm.lean` | 103 | B | F093, F103 |
| F101 | `Fredholm/Fredholm.lean` | 120 | B | F061, F103 |
| F102 | `Fredholm/FredholmComplete.lean` | 136 | B | F098, F101 |
| F103 | `Fredholm/GardingForm.lean` | 283 | B | F098 |
| F104 | `Poincare/BoundedDomain.lean` | 69 | B | F105, F109, F187 |
| F105 | `Poincare/BoxSlice.lean` | 177 | B | F108, F111 |
| F106 | `Poincare/Density.lean` | 71 | B | F107, F184 |
| F107 | `Poincare/Domain.lean` | 55 | B | ∅ |
| F108 | `Poincare/Geometry.lean` | 88 | B | F089, F107, F184 |
| F109 | `Poincare/GraphBounded.lean` | 112 | B | F111, F186 |
| F110 | `Poincare/OneDim.lean` | 30 | B | F012 |
| F111 | `Poincare/Slab.lean` | 68 | B | F007 |
| F112 | `Regularity/Boundary/HalfBall.lean` | 131 | S | F133 |
| F113 | `Regularity/Boundary/TangentialDiffQuotient.lean` | 250 | S | F112, F130, F175 |
| F114 | `Regularity/Boundary/TangentialDiffQuotientMem.lean` | 185 | S | F113 |
| F115 | `Regularity/Boundary/WeakQuotientRule.lean` | 266 | S | F134 |
| F116 | `Regularity/Caccioppoli.lean` | 685 | S | F061, F132 |
| F117 | `Regularity/ClassicalSolvability.lean` | 74 | S | F061, F146 |
| F118 | `Regularity/CoeffBridge.lean` | 268 | S | F124 |
| F119 | `Regularity/CoeffC1.lean` | 75 | S | F133, F185 |
| F120 | `Regularity/CoeffC2.lean` | 62 | S | F119, F185 |
| F121 | `Regularity/CoeffCk.lean` | 147 | S | F120, F185 |
| F122 | `Regularity/CoeffLip.lean` | 100 | S | F119 |
| F123 | `Regularity/CoeffLipWeakGrad.lean` | 128 | S | F162 |
| F124 | `Regularity/CoeffWkInfty.lean` | 123 | S | F121, F185 |
| F125 | `Regularity/CollarIdentify.lean` | 138 | S | F151, F180 |
| F126 | `Regularity/CutoffCommutator.lean` | 351 | S | F129, F153 |
| F127 | `Regularity/CutoffDatum.lean` | 208 | S | F131, F165 |
| F128 | `Regularity/CutoffDeriv.lean` | 248 | S | F142, F183 |
| F129 | `Regularity/CutoffGradFormula.lean` | 164 | S | F128, F136, F181 |
| F130 | `Regularity/CutoffTower.lean` | 304 | S | F133, F184 |
| F131 | `Regularity/DatumPiece.lean` | 209 | S | F136, F152–F153 |
| F132 | `Regularity/DiffQuotientBound.lean` | 820 | S | F133, F184 |
| F133 | `Regularity/DifferenceQuotient.lean` | 188 | S | F004 |
| F134 | `Regularity/DifferentiatedEquation.lean` | 76 | S | F118, F142, F154 |
| F135 | `Regularity/DifferentiatedWkInfty.lean` | 330 | S | F134, F170 |
| F136 | `Regularity/ExtendCutoff.lean` | 312 | S | F172 |
| F137 | `Regularity/HigherInterior.lean` | 488 | S | F125–F128, F131, F138, F151–F152, F165, F170, F182 |
| F138 | `Regularity/HigherWeakDeriv.lean` | 245 | S | F142 |
| F139 | `Regularity/Interior/EnergyBound.lean` | 746 | S | F118, F122, F141 |
| F140 | `Regularity/Interior/NormBound.lean` | 247 | S | F139 |
| F141 | `Regularity/Interior/Support.lean` | 142 | S | F119, F130, F176 |
| F142 | `Regularity/Interior.lean` | 135 | S | F140 |
| F143 | `Regularity/InteriorCompactSupport.lean` | 151 | S | F005, F116 |
| F144 | `Regularity/InteriorHolderFinite.lean` | 129 | S | F038, F149 |
| F145 | `Regularity/InteriorHolderSolution.lean` | 99 | S | F137, F144 |
| F146 | `Regularity/InteriorSmooth.lean` | 188 | S | F043, F137, F149, F178 |
| F147 | `Regularity/InteriorSmoothGeneral.lean` | 167 | S | F023, F056, F117, F167, F177 |
| F148 | `Regularity/InteriorSmoothGlobal.lean` | 64 | S | F146 |
| F149 | `Regularity/IteratedFamily.lean` | 125 | S | F034, F049, F051, F138 |
| F150 | `Regularity/IteratedNorm.lean` | 104 | S | F138 |
| F151 | `Regularity/IteratedRestrict.lean` | 78 | S | F138 |
| F152 | `Regularity/IteratedSum.lean` | 142 | S | F172 |
| F153 | `Regularity/L2Pairing.lean` | 192 | S | F172 |
| F154 | `Regularity/LeibnizWkInfty.lean` | 283 | S | F116, F142, F171 |
| F155 | `Regularity/Local/Caccioppoli.lean` | 92 | S | F163 |
| F156 | `Regularity/Local/Classical.lean` | 300 | S | F150, F159, F168 |
| F157 | `Regularity/Local/Datum.lean` | 215 | S | F125, F131, F160 |
| F158 | `Regularity/Local/Evans.lean` | 168 | S | F161 |
| F159 | `Regularity/Local/HigherInterior.lean` | 255 | S | F137, F157 |
| F160 | `Regularity/Local/InteriorH2.lean` | 266 | S | F155, F162, F179 |
| F161 | `Regularity/Local/InteriorSmooth.lean` | 95 | S | F148, F159 |
| F162 | `Regularity/Local/Reduction.lean` | 369 | S | F154, F163 |
| F163 | `Regularity/Local/WeakSolution.lean` | 374 | S | F076, F167, F192 |
| F164 | `Regularity/LocalWeakForm.lean` | 94 | S | F134, F182 |
| F165 | `Regularity/LocalWeakFormWkInfty.lean` | 175 | S | F121, F135, F164 |
| F166 | `Regularity/Localise/CutoffProduct.lean` | 125 | S | F116, F130, F170 |
| F167 | `Regularity/Localise/Datum.lean` | 236 | S | F146, F169 |
| F168 | `Regularity/Localise/FiniteOrder.lean` | 208 | S | F167 |
| F169 | `Regularity/Localise/LocalOp.lean` | 338 | S | F166 |
| F170 | `Regularity/LowerOrderWkInfty.lean` | 208 | S | F061, F118 |
| F171 | `Regularity/MollifyWkInfty.lean` | 182 | S | F124 |
| F172 | `Regularity/MulIterated.lean` | 209 | S | F135, F138 |
| F173 | `Regularity/OuterCutoffTower.lean` | 111 | S | F142 |
| F174 | `Regularity/PointwiseEquation.lean` | 376 | S | F051, F075, F117, F164 |
| F175 | `Regularity/RestrictedDiffQuotient.lean` | 248 | S | F143 |
| F176 | `Regularity/RestrictedDiffQuotientMem.lean` | 212 | S | F175 |
| F177 | `Regularity/SmoothBdd.lean` | 228 | S | F091, F094, F118, F122, F170 |
| F178 | `Regularity/SmoothGlue.lean` | 188 | S | F138 |
| F179 | `Regularity/TestFnCut.lean` | 128 | S | F116 |
| F180 | `Regularity/WeakDerivOnSymm.lean` | 174 | S | F134, F181 |
| F181 | `Regularity/WeakDerivUnique.lean` | 86 | S | F132, F193 |
| F182 | `Regularity/WeakFormDense.lean` | 182 | B | F061 |
| F183 | `Regularity/WeakLimit.lean` | 146 | S | F132 |
| F184 | `Sobolev/Basic.lean` | 538 | B | ∅ |
| F185 | `Sobolev/Coefficients.lean` | 150 | B | F184 |
| F186 | `Sobolev/Graph.lean` | 572 | B | F193 |
| F187 | `Sobolev/GraphEuclidean.lean` | 380 | B | F184, F186 |
| F188 | `Sobolev/GraphHaar.lean` | 187 | B | F186 |
| F189 | `Sobolev/GraphIsometry.lean` | 209 | B | F186 |
| F190 | `Sobolev/GraphLattice.lean` | 359 | B | F011, F027, F050, F186, F194 |
| F191 | `Sobolev/GraphLimits.lean` | 111 | B | F184 |
| F192 | `Sobolev/H01Lattice.lean` | 186 | S | F024, F052, F057, F065, F092, F190 |
| F193 | `Sobolev/WeakDeriv.lean` | 436 | B | F013 |
| F194 | `Sobolev/WeakDerivClassical.lean` | 230 | B | F011, F193 |
| F195 | `Sobolev/WeakDerivMulti.lean` | 440 | S | F052, F138, F184, F193 |
| F196 | `Sobolev/Wkp.lean` | 193 | S | F195 |
| F197 | `Sobolev/Wkp0.lean` | 172 | S | F196 |
| F198 | `Sobolev/WkpBridge.lean` | 289 | S | F132, F184, F187, F197 |
| F199 | `Spectrum/BallDimension.lean` | 406 | S | F028, F202, F205 |
| F200 | `Spectrum/CompactSpectrum.lean` | 219 | B | F098 |
| F201 | `Spectrum/DivForm.lean` | 96 | B | F100, F203, F212 |
| F202 | `Spectrum/EigenFamily.lean` | 223 | S | F204 |
| F203 | `Spectrum/GardingSigma.lean` | 262 | B | F103, F200 |
| F204 | `Spectrum/HigherEigenvalues.lean` | 299 | S | F214 |
| F205 | `Spectrum/Multiplicity.lean` | 108 | S | F214 |
| F206 | `Spectrum/PoincareBall.lean` | 318 | S | F001, F076, F088, F207 |
| F207 | `Spectrum/PoincareWirtinger.lean` | 285 | S | F026, F067, F211 |
| F208 | `Spectrum/RellichDischarge.lean` | 285 | S | F003–F005, F212 |
| F209 | `Spectrum/RellichGeneral.lean` | 65 | S | F187, F189, F208 |
| F210 | `Spectrum/RellichHaar.lean` | 55 | S | F188, F209 |
| F211 | `Spectrum/RellichW12.lean` | 337 | S | F035, F067, F075, F078, F175, F208 |
| F212 | `Spectrum/Spectrum.lean` | 319 | B | F089, F099 |
| F213 | `Spectrum/SpectrumSigma.lean` | 95 | B | F102, F203 |
| F214 | `Spectrum/Variational.lean` | 529 | S | F002, F015, F104, F208 |

## Appendix B. Explicit headline import sets and line totals

The containing file is excluded from the import columns and included only in the
last two columns. Definitions and theorems in the same file use this same row.

| Root F | I(F), explicit transitive imports | Import files | Import lines | Files including F | Lines including F |
|---|---|---:|---:|---:|---:|
| F008 | ∅ | 0 | 0 | 1 | 83 |
| F011 | ∅ | 0 | 0 | 1 | 131 |
| F015 | ∅ | 0 | 0 | 1 | 228 |
| F020 | F017–F018, F021 | 3 | 631 | 4 | 856 |
| F022 | F003–F005, F007, F012–F014, F056, F060–F061, F089–F090, F092–F093, F095, F098–F109, F111, F184–F189, F193, F200–F201, F203, F208–F210, F212 | 42 | 8739 | 43 | 8854 |
| F023 | F003–F005, F007, F012–F014, F056, F060–F061, F089–F090, F092–F093, F095, F098–F109, F111, F184–F187, F189, F193, F200–F201, F203, F208–F209, F212 | 40 | 8497 | 41 | 8612 |
| F024 | F011, F013, F027, F050–F052, F184, F193–F194 | 9 | 2879 | 10 | 3054 |
| F027 | F011 | 1 | 131 | 2 | 595 |
| F028 | F001–F007, F009–F015, F027, F035, F040–F042, F047, F052, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F184–F187, F193–F194, F208, F212 | 49 | 12279 | 50 | 12426 |
| F029 | F001–F007, F009–F015, F027–F028, F035, F040–F042, F047, F052, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F184–F187, F193–F194, F208, F212 | 50 | 12426 | 51 | 12570 |
| F030 | F011, F013, F027, F031, F033–F034, F040–F041, F045, F052–F053, F068–F072, F074, F077, F079–F086, F184, F193–F194 | 29 | 8720 | 30 | 8904 |
| F031 | F011, F013, F027, F033–F034, F040–F041, F045, F052–F053, F068–F072, F074, F077, F079–F086, F184, F193–F194 | 28 | 8634 | 29 | 8720 |
| F032 | F011, F013, F025, F027, F030–F031, F033–F034, F040–F041, F043, F045, F052–F053, F068–F072, F074, F077, F079–F086, F184, F193–F194 | 32 | 9073 | 33 | 9166 |
| F033 | F011, F013, F027, F034, F040–F041, F052–F053, F068–F072, F074, F077, F079–F086, F184, F193–F194 | 26 | 8042 | 27 | 8199 |
| F035 | F011, F013, F027, F040–F041, F052, F184, F193–F194 | 9 | 3710 | 10 | 4029 |
| F037 | F011, F013, F025, F027, F034, F038, F040–F041, F043, F045, F052–F053, F184, F193–F194 | 15 | 4975 | 16 | 5133 |
| F039 | F004–F005, F007, F011–F014, F027, F034, F040–F041, F049, F052–F053, F056, F060–F061, F089–F090, F092–F093, F095, F104–F109, F111, F116, F118–F122, F124, F130, F132–F133, F139–F143, F175–F176, F184–F187, F193–F194 | 52 | 13796 | 53 | 14077 |
| F040 | F011, F013, F027, F041, F052, F184, F193–F194 | 8 | 2800 | 9 | 3710 |
| F042 | F003–F007, F011–F014, F027, F035, F040–F041, F052, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F184–F187, F193–F194, F208, F212 | 42 | 10684 | 43 | 10963 |
| F044 | F011, F013, F025, F027, F030–F034, F037–F038, F040–F041, F043, F045, F052–F053, F068–F072, F074, F077, F079–F086, F184, F193–F194 | 35 | 9485 | 36 | 9753 |
| F045 | F011, F013, F027, F034, F040–F041, F052–F053, F184, F193–F194 | 11 | 4210 | 12 | 4645 |
| F048 | F007, F011–F013, F027, F035, F040–F041, F052, F056, F060–F061, F089–F090, F092–F093, F095, F104–F109, F111, F184–F187, F193–F194 | 30 | 7887 | 31 | 7980 |
| F050 | F011, F013, F027, F193–F194 | 5 | 1306 | 6 | 1896 |
| F053 | F011, F013, F027, F193–F194 | 5 | 1306 | 6 | 1494 |
| F054 | F055, F184 | 2 | 1528 | 3 | 1807 |
| F055 | F184 | 1 | 538 | 2 | 1528 |
| F056 | F007, F012–F013, F089–F090, F093, F106–F107, F109, F111, F184, F186, F193 | 13 | 3046 | 14 | 3113 |
| F061 | F007, F012–F013, F056, F060, F089–F090, F092–F093, F095, F104–F109, F111, F184–F187, F193 | 22 | 4578 | 23 | 4877 |
| F062 | F055, F063–F064, F184 | 4 | 2637 | 5 | 2914 |
| F063 | F055, F184 | 2 | 1528 | 3 | 2201 |
| F064 | F055, F063, F184 | 3 | 2201 | 4 | 2637 |
| F065 | F007, F011–F013, F024, F027, F033–F034, F040–F041, F050–F053, F056–F057, F060–F061, F068–F072, F074–F075, F077, F079–F086, F089–F090, F092–F093, F095, F104–F109, F111, F184–F187, F190, F193–F194 | 53 | 13712 | 54 | 13922 |
| F066 | F007, F011–F013, F024, F027, F033–F036, F040–F041, F050–F053, F056–F058, F060–F061, F065, F068–F072, F074–F075, F077, F079–F086, F089–F090, F092–F093, F095, F104–F109, F111, F184–F187, F189–F190, F192–F194 | 59 | 15504 | 60 | 15612 |
| F067 | F011, F013, F027, F034, F040–F041, F052–F053, F068–F072, F074, F077, F084–F086, F184, F193–F194 | 21 | 6659 | 22 | 6859 |
| F069 | F011, F013, F027, F034, F040–F041, F052–F053, F068, F071–F072, F074, F077, F084–F086, F184, F193–F194 | 19 | 5869 | 20 | 6202 |
| F070 | F011, F013, F027, F034, F040–F041, F052–F053, F068–F069, F071–F072, F074, F077, F084–F086, F184, F193–F194 | 20 | 6202 | 21 | 6659 |
| F075 | F011, F013, F027, F033–F034, F040–F041, F051–F053, F068–F072, F074, F077, F079–F086, F184, F193–F194 | 28 | 8272 | 29 | 8490 |
| F076 | F011, F013, F027, F033–F035, F040–F041, F051–F053, F068–F075, F077–F086, F184, F193–F194 | 32 | 9041 | 33 | 9362 |
| F078 | F011, F013, F027, F034, F040–F041, F052–F053, F068–F072, F074, F077, F079–F086, F184, F193–F194 | 26 | 8042 | 27 | 8168 |
| F079 | F011, F013, F027, F034, F040–F041, F052–F053, F068–F072, F074, F077, F080, F082–F086, F184, F193–F194 | 24 | 7258 | 25 | 7647 |
| F080 | F013, F052, F068, F184, F193 | 5 | 1569 | 6 | 1715 |
| F081 | F011, F013, F027, F034, F040–F041, F052–F053, F068–F072, F074, F077, F079–F080, F082–F086, F184, F193–F194 | 25 | 7647 | 26 | 8042 |
| F082 | F011, F013, F027, F034, F040–F041, F052–F053, F068–F072, F074, F077, F084–F086, F184, F193–F194 | 21 | 6659 | 22 | 6799 |
| F083 | F011, F013, F027, F034, F040–F041, F052–F053, F068, F184, F193–F194 | 12 | 4388 | 13 | 4701 |
| F086 | F011, F013, F027, F034, F040–F041, F052–F053, F068, F071, F085, F184, F193–F194 | 14 | 4761 | 15 | 4986 |
| F087 | F008, F011, F013, F027, F052, F068, F084, F088, F184, F193 | 10 | 2481 | 11 | 2584 |
| F088 | F013, F052, F068, F084, F184, F193 | 6 | 1729 | 7 | 1803 |
| F093 | F013, F089–F090, F106–F107, F184, F186, F193 | 8 | 2318 | 9 | 2491 |
| F097 | F013, F186, F193 | 3 | 1053 | 4 | 1199 |
| F098 | ∅ | 0 | 0 | 1 | 415 |
| F102 | F007, F012–F013, F056, F060–F061, F089–F090, F092–F093, F095, F098, F101, F103–F109, F111, F184–F187, F193 | 26 | 5695 | 27 | 5831 |
| F103 | F098 | 1 | 415 | 2 | 698 |
| F109 | F007, F012–F013, F111, F184, F186, F193 | 7 | 2034 | 8 | 2146 |
| F111 | F007, F012, F184 | 3 | 913 | 4 | 981 |
| F132 | F004, F007, F012, F014, F133, F184 | 6 | 1961 | 7 | 2781 |
| F133 | F004, F007, F012, F014, F184 | 5 | 1773 | 6 | 1961 |
| F137 | F004–F005, F007, F012–F014, F056, F060–F061, F089–F090, F092–F093, F095, F104–F109, F111, F116, F118–F122, F124–F136, F138–F143, F151–F154, F164–F165, F170–F172, F175–F176, F180–F187, F193 | 66 | 14917 | 67 | 15405 |
| F142 | F004–F005, F007, F012–F014, F056, F060–F061, F089–F090, F092–F093, F095, F104–F109, F111, F116, F118–F122, F124, F130, F132–F133, F139–F141, F143, F175–F176, F184–F187, F193 | 42 | 10350 | 43 | 10485 |
| F144 | F004–F005, F007, F011–F014, F025, F027, F034, F038, F040–F041, F043, F045, F049, F051–F053, F056, F060–F061, F089–F090, F092–F093, F095, F104–F109, F111, F116, F118–F122, F124, F130, F132–F133, F138–F143, F149, F175–F176, F184–F187, F193–F194 | 59 | 15004 | 60 | 15133 |
| F145 | F004–F005, F007, F011–F014, F025, F027, F034, F038, F040–F041, F043, F045, F049, F051–F053, F056, F060–F061, F089–F090, F092–F093, F095, F104–F109, F111, F116, F118–F122, F124–F144, F149, F151–F154, F164–F165, F170–F172, F175–F176, F180–F187, F193–F194 | 83 | 19808 | 84 | 19907 |
| F146 | F004–F005, F007, F011–F014, F025, F027, F034, F040–F041, F043, F045, F049, F051–F053, F056, F060–F061, F089–F090, F092–F093, F095, F104–F109, F111, F116, F118–F122, F124–F143, F149, F151–F154, F164–F165, F170–F172, F175–F176, F178, F180–F187, F193–F194 | 82 | 19706 | 83 | 19894 |
| F147 | F003–F005, F007, F011–F014, F023, F025, F027, F034, F040–F041, F043, F045, F049, F051–F053, F056, F060–F061, F089–F095, F098–F109, F111, F116–F122, F124–F143, F146, F149, F151–F154, F164–F167, F169–F172, F175–F178, F180–F187, F189, F193–F194, F200–F201, F203, F208–F209, F212 | 105 | 24038 | 106 | 24205 |
| F174 | F004–F005, F007, F011–F014, F025, F027, F033–F034, F040–F041, F043, F045, F049, F051–F053, F056, F060–F061, F068–F072, F074–F075, F077, F079–F086, F089–F090, F092–F093, F095, F104–F109, F111, F116–F122, F124–F143, F146, F149, F151–F154, F164–F165, F170–F172, F175–F176, F178, F180–F187, F193–F194 | 101 | 24175 | 102 | 24551 |
| F184 | ∅ | 0 | 0 | 1 | 538 |
| F186 | F013, F193 | 2 | 481 | 3 | 1053 |
| F192 | F007, F011–F013, F024, F027, F033–F034, F040–F041, F050–F053, F056–F057, F060–F061, F065, F068–F072, F074–F075, F077, F079–F086, F089–F090, F092–F093, F095, F104–F109, F111, F184–F187, F190, F193–F194 | 54 | 13922 | 55 | 14108 |
| F193 | F013 | 1 | 45 | 2 | 481 |
| F194 | F011, F013, F193 | 3 | 612 | 4 | 842 |
| F195 | F004–F005, F007, F012–F014, F052, F056, F060–F061, F089–F090, F092–F093, F095, F104–F109, F111, F116, F118–F122, F124, F130, F132–F133, F138–F143, F175–F176, F184–F187, F193 | 45 | 11102 | 46 | 11542 |
| F196 | F004–F005, F007, F012–F014, F052, F056, F060–F061, F089–F090, F092–F093, F095, F104–F109, F111, F116, F118–F122, F124, F130, F132–F133, F138–F143, F175–F176, F184–F187, F193, F195 | 46 | 11542 | 47 | 11735 |
| F197 | F004–F005, F007, F012–F014, F052, F056, F060–F061, F089–F090, F092–F093, F095, F104–F109, F111, F116, F118–F122, F124, F130, F132–F133, F138–F143, F175–F176, F184–F187, F193, F195–F196 | 47 | 11735 | 48 | 11907 |
| F199 | F001–F007, F009–F015, F027–F028, F035, F040–F042, F047, F052, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F184–F187, F193–F194, F202, F204–F205, F208, F212, F214 | 54 | 13585 | 55 | 13991 |
| F200 | F098 | 1 | 415 | 2 | 634 |
| F202 | F002–F005, F007, F012–F015, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F184–F187, F193, F204, F208, F212, F214 | 38 | 8780 | 39 | 9003 |
| F204 | F002–F005, F007, F012–F015, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F184–F187, F193, F208, F212, F214 | 37 | 8481 | 38 | 8780 |
| F205 | F002–F005, F007, F012–F015, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F184–F187, F193, F208, F212, F214 | 37 | 8481 | 38 | 8589 |
| F206 | F001, F003–F005, F007, F011–F014, F026–F027, F033–F035, F040–F041, F051–F053, F056, F060–F061, F067–F086, F088–F090, F092–F093, F095, F098–F099, F101–F109, F111, F116, F132–F133, F143, F175, F184–F187, F193–F194, F207–F208, F211–F212 | 75 | 19222 | 76 | 19540 |
| F207 | F003–F005, F007, F011–F014, F026–F027, F033–F035, F040–F041, F051–F053, F056, F060–F061, F067–F072, F074–F075, F077–F086, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F116, F132–F133, F143, F175, F184–F187, F193–F194, F208, F211–F212 | 70 | 18330 | 71 | 18615 |
| F208 | F003–F005, F007, F012–F014, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F184–F187, F193, F212 | 33 | 7258 | 34 | 7543 |
| F209 | F003–F005, F007, F012–F014, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F184–F187, F189, F193, F208, F212 | 35 | 7752 | 36 | 7817 |
| F211 | F003–F005, F007, F011–F014, F027, F033–F035, F040–F041, F051–F053, F056, F060–F061, F067–F072, F074–F075, F077–F086, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F116, F132–F133, F143, F175, F184–F187, F193–F194, F208, F212 | 68 | 17751 | 69 | 18088 |
| F212 | F007, F012–F013, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F184–F187, F193 | 28 | 5933 | 29 | 6252 |
| F213 | F007, F012–F013, F056, F060–F061, F089–F090, F092–F093, F095, F098, F101–F109, F111, F184–F187, F193, F200, F203 | 29 | 6312 | 30 | 6407 |
| F214 | F002–F005, F007, F012–F015, F056, F060–F061, F089–F090, F092–F093, F095, F098–F099, F101–F109, F111, F184–F187, F193, F208, F212 | 36 | 7952 | 37 | 8481 |
