# Fidelity comparison: Rectangle-Poincare-Lemma

## Source premises and quantifiers

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex:288`, domain Ω=(0,T)×(0,1) with positive time horizon; lines 497–619, Linking Lemma; lines 625–659, uniqueness proof. The Linking Lemma quantifies over classical φ in C² of the closure with φ_x>0 solving the associated PDE, or over classical (u,m) in C²×C¹ of the closure solving the MFP with m>0 and u(0,0)=0. The Hamiltonian and positive density assumptions belong to that PDE theorem. The calculus used in its proof concerns real functions, Lebesgue integrals, continuous boundary derivatives, mixed partial symmetry, slice FTC, differentiation of partial primitives, and the field P=m, Q=mD_pH with P_t=Q_x. Its potential has φ_x=P, φ_t=Q, corner normalization zero, and is C² on the closure. Uniqueness compares two classical potentials with the same boundary values: integration by parts has no boundary term, a continuous nonnegative integrand of zero integral vanishes, and equality of both partials makes the difference constant. These supporting calculus facts are not separately printed theorems for arbitrary functions or arbitrary rectangles. Removing PDE hypotheses is justified only as a separately identified auxiliary result with its own proof, not as a formalization of the full Linking Lemma or uniqueness theorem.

Process limitation: the initial note read exposed its generated Lean excerpt before this source reconstruction was written. No other auditor’s comparison was read. Thus the requested source-before-any-Lean exposure protocol was not fully met; the mathematical comparisons below do not erase that limitation.

The standing PDE assumptions, checked at main.tex:412–421 and :465–467, are H and D_pH in C¹, superlinear coercivity, D_ppH>0, and strictly positive C¹ probability densities m₀,m_T. These are not imported as irrelevant hypotheses into the elementary calculus facts. The cited bibliography key in `bibliography/mfgv10_nn.bib:16347` identifies the local source title and authors.

## Source-to-note and note-to-Lean checks

The targets at `lean/AnalysisBase/Domains/RectanglePotential.lean:170` and :217 match uniqueness up to a constant and existence of a normalized C² potential, unique ON R among C¹ competitors. The source explicitly invokes the Poincaré lemma at main.tex:578–586 and states the potential equations and normalization. The note openly specifies the closed-rectangle version and the boundary-point normalization. This is a directly invoked result rather than a claim to have formalized the whole Linking Lemma. Arbitrary rectangle endpoints and arbitrary compatible C¹ fields are justified by plan.md section 14 and the following proof.

Independent proof sketch: define φ(t,x)=∫_c^x P(t,y)dy+∫_a^t Q(s,c)ds. Extend P_t=Q_x from the dense interior to R by continuity. FTC and differentiation under the integral give φ_x=P and φ_t=Q(t,x)-Q(t,c)+Q(t,c)=Q(t,x). Both partials are C¹, giving φ in C², and both integrals vanish at (a,c). For two potentials the difference has both partials zero in the interior, hence is constant on R. The constant is exactly φ₁(a,c)-φ₂(a,c); normalization forces it to zero.

Witness dependence: φ depends on P,Q and the rectangle before ψ is universally quantified. C depends on φ₁,φ₂ and the rectangle, not on z. Uniqueness is pointwise only on R, never as global functions on the plane. This is essential because extensions outside R are arbitrary. Nonvacuity: P=1,Q=0 gives φ=x-c; φ+5 tests uniqueness up to constants, and normalization excludes it. P=t,Q=0 fails compatibility. Integrability and derivative existence follow from C¹ compact-rectangle calculus; there are no hidden bundles or fallback values.

## Binder and hypothesis table

Repeated binders are listed for each target; `R` means the closed rectangle and `Ω` its open interior. Generalized elementary hypotheses are classified under the Euclidean-setting rule; the proof sketch above supplies its required justification. This does not waive the separate project-lemma metadata requirement.

| Binder or hypothesis | Classification |
|---|---|
| `rect_poincare_lemma.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_poincare_lemma.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_poincare_lemma.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_poincare_lemma.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_poincare_lemma.hab`: `a < b` | standing |
| `rect_poincare_lemma.hcd`: `c < d` | standing |
| `rect_poincare_lemma.P`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_poincare_lemma.Q`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_poincare_lemma.hP`: `ContDiffOn ℝ 1 P (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_poincare_lemma.hQ`: `ContDiffOn ℝ 1 Q (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_poincare_lemma.hcompat`: `∀ z ∈ Ioo a b ×ˢ Ioo c d, fderivWithin ℝ P (Icc a b ×ˢ Icc c d) z (1, 0) = fderivWithin ℝ Q (Icc a b ×ˢ Icc c d) z (0, 1)` | source |
| `rect_potential_unique_up_to_const.a`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_potential_unique_up_to_const.b`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_potential_unique_up_to_const.c`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_potential_unique_up_to_const.d`: `ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_potential_unique_up_to_const.hab`: `a < b` | standing |
| `rect_potential_unique_up_to_const.hcd`: `c < d` | standing |
| `rect_potential_unique_up_to_const.φ₁`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_potential_unique_up_to_const.φ₂`: `ℝ × ℝ → ℝ` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_potential_unique_up_to_const.hφ₁`: `ContDiffOn ℝ 1 φ₁ (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_potential_unique_up_to_const.hφ₂`: `ContDiffOn ℝ 1 φ₂ (Icc a b ×ˢ Icc c d)` | ruled (plan.md section 14, explicit Euclidean calculus setting; proof above) |
| `rect_potential_unique_up_to_const.ht`: `∀ z ∈ Ioo a b ×ˢ Ioo c d, fderivWithin ℝ φ₁ (Icc a b ×ˢ Icc c d) z (1, 0) = fderivWithin ℝ φ₂ (Icc a b ×ˢ Icc c d) z (1, 0)` | source |
| `rect_potential_unique_up_to_const.hx`: `∀ z ∈ Ioo a b ×ˢ Ioo c d, fderivWithin ℝ φ₁ (Icc a b ×ˢ Icc c d) z (0, 1) = fderivWithin ℝ φ₂ (Icc a b ×ˢ Icc c d) z (0, 1)` | source |
| z in hcompat | source |
| z ∈ Ω in hcompat | source |
| z in ht | source |
| z ∈ Ω in ht | source |
| z in hx | source |
| z ∈ Ω in hx | source |
| C in uniqueness-up-to-constant conclusion | source |
| z in each constant-equality conclusion | source |
| z ∈ R in each constant-equality conclusion | source |
| φ in existence conclusion | source |
| φ is C² on R | source |
| φ(a,c)=0 | source |
| z in potential-partials conclusion | source |
| z ∈ R in potential-partials conclusion | standing |
| ψ, universally quantified competitor | source |
| ψ is C¹ on R | ruled (plan.md section 14; uniqueness proof above only needs first derivatives) |
| ψ(a,c)=0 | source |
| z in competitor partial identities | source |
| z ∈ Ω in competitor partial identities | source |
| ψ_x=P and ψ_t=Q on Ω | source |
| z in final equality | source |
| z ∈ R in final equality | standing |

| s, each coordinate-slice or first-variable integral dummy argument where present | typing |
| y, each coordinate-slice or second-variable integral dummy argument where present | typing |
| z, each function lambda or bulk-integral dummy argument where present | typing |
| w, each nested-derivative or primitive lambda argument where present | typing |

Integration, derivative and function lambda variables (s, y, z or w where used) are bound dummy arguments of the displayed operators, classified as typing; they impose no hypotheses. There are no project-defined structure fields in these statement closures.

## Definitions, traps, and mechanical check

Body: PASS for the standard coordinate derivatives, rectangles, and integrals used here. Carrier/type: PASS, real-valued functions on the real plane with restricted Lebesgue measure and closed-set regularity. Representative independence: PASS on R; statements use actual functions, and within derivatives depend only on their restriction near the point within R. Characterization: PASS for the mathematical calculus claim, with the source-scope qualifications above. Arbitrary choice: PASS; unique derivatives prevent fallback ambiguity, and no choice-dependent constant is smuggled into a hypothesis. These are theorem audits, not new definition declarations.

The known compact-support, L∞ duality, vector-valued target completeness, and bounded-L¹ weak-subsequence traps do not occur. `mfg.py coherence` reported no statement-specific or nullary-Prop warning for these targets. It exited 1 for two unrelated stale generated book editions (book and status), and reported 475 upstream declarations without notes globally. Those files were not regenerated. All target signatures in this module were compared with its challenge after whitespace normalization and agreed; this is a textual check, not a new kernel run.

Verdict: PASS — the source-invoked Poincaré and constant-difference assertions are faithfully expressed in the disclosed closed-rectangle setting, with the witness dependencies and interior/boundary distinction preserved. This is a mathematical verdict subject to the process limitation recorded above.

Form validation: `mfg.py audit-form` accepted this comparison’s verdict line, binder table, classifications, ruling references and relative paths. No audit record was made.
