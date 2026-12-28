# Fidelity comparison: Rectangle-Integration-By-Parts-Zero-Boundary

## Source premises and quantifiers

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex:288`, domain Ω=(0,T)×(0,1) with positive time horizon; lines 497–619, Linking Lemma; lines 625–659, uniqueness proof. The Linking Lemma quantifies over classical φ in C² of the closure with φ_x>0 solving the associated PDE, or over classical (u,m) in C²×C¹ of the closure solving the MFP with m>0 and u(0,0)=0. The Hamiltonian and positive density assumptions belong to that PDE theorem. The calculus used in its proof concerns real functions, Lebesgue integrals, continuous boundary derivatives, mixed partial symmetry, slice FTC, differentiation of partial primitives, and the field P=m, Q=mD_pH with P_t=Q_x. Its potential has φ_x=P, φ_t=Q, corner normalization zero, and is C² on the closure. Uniqueness compares two classical potentials with the same boundary values: integration by parts has no boundary term, a continuous nonnegative integrand of zero integral vanishes, and equality of both partials makes the difference constant. These supporting calculus facts are not separately printed theorems for arbitrary functions or arbitrary rectangles. Removing PDE hypotheses is justified only as a separately identified auxiliary result with its own proof, not as a formalization of the full Linking Lemma or uniqueness theorem.

Process limitation: the initial note read exposed its generated Lean excerpt before this source reconstruction was written. No other auditor’s comparison was read. Thus the requested source-before-any-Lean exposure protocol was not fully met; the mathematical comparisons below do not erase that limitation.

The standing PDE assumptions, checked at main.tex:412–421 and :465–467, are H and D_pH in C¹, superlinear coercivity, D_ppH>0, and strictly positive C¹ probability densities m₀,m_T. These are not imported as irrelevant hypotheses into the elementary calculus facts. The cited bibliography key in `bibliography/mfgv10_nn.bib:16347` identifies the local source title and authors.

## Source-to-note and note-to-Lean checks

The seven signatures at `lean/AnalysisBase/Domains/RectangleParts.lean:76`, :363, :395, :425, :447, :469 and :491 match frontier equality, two weak-flux and two C¹ zero-boundary identities, and two self-pairings. The frontier theorem alone has no strict inequalities, correctly including empty and degenerate rectangles; all analytic statements require both strict inequalities. The closed rectangle frontier equals the open rectangle boundary when nondegenerate.

Independent proof sketch: R is closed and its interior is the product of open intervals, hence frontier R=R minus its interior even in degenerate cases. The side points in the IBP boundary terms lie on this frontier, so g vanishes there. Apply the full boundary IBP formulas, obtaining zero boundary term. Taking f=g gives I=-I over the reals, hence I=0. Integrability follows from the same product bounds and almost-everywhere slice Fubini argument as the full formula. This proves the arbitrary rectangle variant of the source's cancellation, under plan.md section 14.

Vacuity and stress checks: g=t(1-t)x(1-x) on the unit square is nonzero inside, smooth, and zero on all four sides; the identities genuinely cancel. Without the boundary hypothesis g=t gives the first self-pairing integral 1/2. No derivative or integral is a junk value. There are no conclusion constants or existential witnesses.

## Binder and hypothesis table

Repeated binders are listed for each target; `R` means the closed rectangle and `Ω` its open interior. Generalized elementary hypotheses are classified under the Euclidean-setting rule; the proof sketch above supplies its required justification. This does not waive the separate project-lemma metadata requirement.

| Binder or hypothesis | Classification |
|---|---|
| `rect_frontier_eq.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_frontier_eq.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_frontier_eq.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_frontier_eq.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.hab`: `a < b` | standing |
| `rect_ibp_weak_zero_boundary_fst.hcd`: `c < d` | standing |
| `rect_ibp_weak_zero_boundary_fst.G`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.G'`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.g`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.hG`: `ContinuousOn G (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.hG_deriv`: `∀ t ∈ Ioo a b, ∀ x ∈ Ioo c d, HasDerivAt (fun s => G (s, x)) (G' (t, x)) t` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.hG'_int`: `IntegrableOn G' (Ioo a b ×ˢ Ioo c d) volume` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.hg`: `ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_fst.hg_bdry`: `∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0` | source |
| `rect_ibp_weak_zero_boundary_snd.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_snd.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_snd.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_snd.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_snd.hab`: `a < b` | standing |
| `rect_ibp_weak_zero_boundary_snd.hcd`: `c < d` | standing |
| `rect_ibp_weak_zero_boundary_snd.G`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_snd.G'`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_snd.g`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_snd.hG`: `ContinuousOn G (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_snd.hG_deriv`: `∀ t ∈ Ioo a b, ∀ x ∈ Ioo c d, HasDerivAt (fun y => G (t, y)) (G' (t, x)) x` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_snd.hG'_int`: `IntegrableOn G' (Ioo a b ×ˢ Ioo c d) volume` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_snd.hg`: `ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_weak_zero_boundary_snd.hg_bdry`: `∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0` | source |
| `rect_ibp_zero_boundary_fst.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_fst.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_fst.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_fst.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_fst.hab`: `a < b` | standing |
| `rect_ibp_zero_boundary_fst.hcd`: `c < d` | standing |
| `rect_ibp_zero_boundary_fst.f`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_fst.g`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_fst.hf`: `ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_fst.hg`: `ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_fst.hg_bdry`: `∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0` | source |
| `rect_ibp_zero_boundary_snd.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_snd.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_snd.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_snd.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_snd.hab`: `a < b` | standing |
| `rect_ibp_zero_boundary_snd.hcd`: `c < d` | standing |
| `rect_ibp_zero_boundary_snd.f`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_snd.g`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_snd.hf`: `ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_snd.hg`: `ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_zero_boundary_snd.hg_bdry`: `∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0` | source |
| `rect_ibp_self_fst.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_fst.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_fst.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_fst.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_fst.hab`: `a < b` | standing |
| `rect_ibp_self_fst.hcd`: `c < d` | standing |
| `rect_ibp_self_fst.g`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_fst.hg`: `ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_fst.hg_bdry`: `∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0` | source |
| `rect_ibp_self_snd.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_snd.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_snd.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_snd.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_snd.hab`: `a < b` | standing |
| `rect_ibp_self_snd.hcd`: `c < d` | standing |
| `rect_ibp_self_snd.g`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_snd.hg`: `ContDiffOn ℝ 1 g (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_ibp_self_snd.hg_bdry`: `∀ z ∈ frontier (Icc a b ×ˢ Icc c d), g z = 0` | source |
| t inside hG_deriv (each weak target) | source |
| t ∈ (a,b) inside hG_deriv | source |
| x inside hG_deriv (each weak target) | source |
| x ∈ (c,d) inside hG_deriv | source |
| z inside hg_bdry (each analytic target) | source |
| z ∈ frontier R inside hg_bdry | source |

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
