# Fidelity comparison: Rectangle-C1-Partial-Derivatives

## Source premises and quantifiers

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex:288`, domain Ω=(0,T)×(0,1) with positive time horizon; lines 497–619, Linking Lemma; lines 625–659, uniqueness proof. The Linking Lemma quantifies over classical φ in C² of the closure with φ_x>0 solving the associated PDE, or over classical (u,m) in C²×C¹ of the closure solving the MFP with m>0 and u(0,0)=0. The Hamiltonian and positive density assumptions belong to that PDE theorem. The calculus used in its proof concerns real functions, Lebesgue integrals, continuous boundary derivatives, mixed partial symmetry, slice FTC, differentiation of partial primitives, and the field P=m, Q=mD_pH with P_t=Q_x. Its potential has φ_x=P, φ_t=Q, corner normalization zero, and is C² on the closure. Uniqueness compares two classical potentials with the same boundary values: integration by parts has no boundary term, a continuous nonnegative integrand of zero integral vanishes, and equality of both partials makes the difference constant. These supporting calculus facts are not separately printed theorems for arbitrary functions or arbitrary rectangles. Removing PDE hypotheses is justified only as a separately identified auxiliary result with its own proof, not as a formalization of the full Linking Lemma or uniqueness theorem.

Process limitation: the initial note read exposed its generated Lean excerpt before this source reconstruction was written. No other auditor’s comparison was read. Thus the requested source-before-any-Lean exposure protocol was not fully met; the mathematical comparisons below do not erase that limitation.

The standing PDE assumptions, checked at main.tex:412–421 and :465–467, are H and D_pH in C¹, superlinear coercivity, D_ppH>0, and strictly positive C¹ probability densities m₀,m_T. These are not imported as irrelevant hypotheses into the elementary calculus facts. The cited bibliography key in `bibliography/mfgv10_nn.bib:16347` identifies the local source title and authors.

## Source-to-note and note-to-Lean checks

The four statements in `lean/AnalysisBase/Domains/RectangleCalculus.lean:82`, :92, :110 and :148 match the four numbered claims. In particular the ambient derivative is used only at interior points; the boundary statements use within derivatives. No regularity outside R is assumed. The arbitrary rectangle is a useful Euclidean generalization under plan.md section 14, not a restriction to globally smooth functions.

Independent proof sketch: each nondegenerate interval has a tangent cone spanning the line, and the product spans the plane. A C¹ within derivative is continuous on a set with unique derivatives; evaluation at either basis vector preserves continuity. Compose with the coordinate inclusions for slice derivatives, using interval unique differentiability to identify derivWithin. At an interior point R is a neighbourhood, so within and ambient derivatives coincide. This proves the general rectangle formulation independently of the paper's PDE assumptions.

Vacuity and stress checks: f(t,x)=tx on the unit square has partials x and t, including corners. An arbitrary discontinuous extension outside R cannot change these within derivatives. Without nondegeneracy, a collapsed interval has insufficient tangent directions; it would not justify these uniqueness claims. No constants or witnesses depend on unlisted data.

## Binder and hypothesis table

Repeated binders are listed for each target; `R` means the closed rectangle and `Ω` its open interior. Generalized elementary hypotheses are classified under the Euclidean-setting rule; the proof sketch above supplies its required justification. This does not waive the separate project-lemma metadata requirement.

| Binder or hypothesis | Classification |
|---|---|
| `rect_uniqueDiffOn.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_uniqueDiffOn.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_uniqueDiffOn.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_uniqueDiffOn.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_uniqueDiffOn.hab`: `a < b` | standing |
| `rect_uniqueDiffOn.hcd`: `c < d` | standing |
| `rect_continuousOn_partials.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_continuousOn_partials.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_continuousOn_partials.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_continuousOn_partials.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_continuousOn_partials.hab`: `a < b` | standing |
| `rect_continuousOn_partials.hcd`: `c < d` | standing |
| `rect_continuousOn_partials.f`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_continuousOn_partials.hf`: `ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivWithinAt_slices.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivWithinAt_slices.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivWithinAt_slices.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivWithinAt_slices.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivWithinAt_slices.hab`: `a < b` | standing |
| `rect_hasDerivWithinAt_slices.hcd`: `c < d` | standing |
| `rect_hasDerivWithinAt_slices.f`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivWithinAt_slices.hf`: `ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivWithinAt_slices.t`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivWithinAt_slices.x`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivWithinAt_slices.ht`: `t ∈ Icc a b` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivWithinAt_slices.hx`: `x ∈ Icc c d` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivAt_interior.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivAt_interior.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivAt_interior.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivAt_interior.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivAt_interior.hab`: `a < b` | standing |
| `rect_hasDerivAt_interior.hcd`: `c < d` | standing |
| `rect_hasDerivAt_interior.f`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivAt_interior.hf`: `ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivAt_interior.t`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivAt_interior.x`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivAt_interior.ht`: `t ∈ Ioo a b` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_hasDerivAt_interior.hx`: `x ∈ Ioo c d` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |

| s, each coordinate-slice or first-variable integral dummy argument where present | typing |
| y, each coordinate-slice or second-variable integral dummy argument where present | typing |
| z, each function lambda or bulk-integral dummy argument where present | typing |
| w, each nested-derivative or primitive lambda argument where present | typing |

Integration, derivative and function lambda variables (s, y, z or w where used) are bound dummy arguments of the displayed operators, classified as typing; they impose no hypotheses. There are no project-defined structure fields in these statement closures.

## Definitions, traps, and mechanical check

Body: PASS for the standard coordinate derivatives, rectangles, and integrals used here. Carrier/type: PASS, real-valued functions on the real plane with restricted Lebesgue measure and closed-set regularity. Representative independence: PASS on R; statements use actual functions, and within derivatives depend only on their restriction near the point within R. Characterization: PASS for the mathematical calculus claim, with the source-scope qualifications above. Arbitrary choice: PASS; unique derivatives prevent fallback ambiguity, and no choice-dependent constant is smuggled into a hypothesis. These are theorem audits, not new definition declarations.

The known compact-support, L∞ duality, vector-valued target completeness, and bounded-L¹ weak-subsequence traps do not occur. `mfg.py coherence` reported no statement-specific or nullary-Prop warning for these targets. It exited 1 for two unrelated stale generated book editions (book and status), and reported 475 upstream declarations without notes globally. Those files were not regenerated. All target signatures in this module were compared with its challenge after whitespace normalization and agreed; this is a textual check, not a new kernel run.

Verdict: FAIL — documentary compliance under plan.md section 7: this is an auxiliary result not separately printed by the cited paper, but the note lacks the required `project-lemma` tag. The mathematical statement and Lean comparison pass the checks above. The Fidelity section must identify this as an auxiliary project result (where already described as “used without statement”, retain that disclosure) and add the tag. This is not a claim that the proved theorem is mathematically false.

Counterexample status: no mathematical counterexample is asserted for this metadata failure; one would contradict the valid proof sketch above. The concrete failing evidence is the note’s front-matter tag list, which contains no `project-lemma`, while the cited source does not print this auxiliary theorem. The stress examples above test the mathematical hypotheses rather than manufacture a counterexample to a true result.

Form validation: `mfg.py audit-form` accepted this comparison’s verdict line, binder table, classifications, ruling references and relative paths. No audit record was made.
