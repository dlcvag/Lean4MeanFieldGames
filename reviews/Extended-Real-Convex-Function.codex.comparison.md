# Fidelity comparison: Extended-Real-Convex-Function

Source premises reconstructed before opening the Lean body: `literature/books/foundations/EkelandTemam1999.pdf`, printed p. 7 (PDF page 22), Chapter I, Section 2.1, Definition 2.1, equation (2.1), visually inspected. V is a real vector space; A is a convex subset; F maps A to the extended reals. Every u,v in A and every lambda in [0,1] satisfy the convex inequality whenever the right side is defined. The following sentence excludes opposite infinities. No topology, properness, or finite dimension is assumed. The source actually prints the CLOSED interval [0,1], contrary to the note's Fidelity sentence. Process limitation: the initial source reconstruction used Tran, but this note cites Ekeland–Temam. I read the note before identifying and inspecting that different source, so the requested source-before-note order was not fully satisfied for this item. The Lean body was still read only after this source reconstruction. The PASS below is the mathematical verdict; a fresh independent source-first review is needed if strict procedural compliance is required.

Inspected definition: `lean/AnalysisBase/Spec/Convex/Basic.lean:52`.

| Binder or hypothesis | Classification |
|---|---|
| E, real vector-space carrier | source |
| AddCommGroup E | typing |
| Module real E | typing |
| F, extended-real function on E | source |
| u, first point | source |
| v, second point | source |
| t, real weight | source |
| 0<=t | source |
| t<=1 | source |
| not (F(u)=top and F(v)=bottom) | source |
| not (F(u)=bottom and F(v)=top) | source |

Source against note: the source permits a convex subset A of a real vector space; this note explicitly defines functions on the whole E, the case A=E. It makes no claim to encode arbitrary non-full domains. Properness and a topology are correctly absent. The source already prints t in [0,1], not (0,1): the note's Fidelity sentence misreports this, but the Statement and Lean match the printed equation. Correct that citation sentence; it is not a change needed to the mathematical definition.

Note against Lean: every u,v and every 0<=t<=1 is tested; each orientation of opposite infinite values is separately excluded. The cast of each finite scalar to EReal is performed before multiplication. The two guards are exactly the undefined-interior-sum exception. At t=0 or 1, any omitted opposite-infinity case would be an identity anyway, so omitting it does not weaken the property.

Definition checks: **body PASS**; **carrier PASS**, a real vector space, with no gratuitous topology or finite-dimension assumption; **representatives PASS**, actual functions, not equivalence classes; **characterization PASS** of the printed Jensen inequality where defined; **choice PASS**, a universally quantified predicate, not a selected extension. The AddCommGroup and Module classes just type the source vector-space operations and add no analytic assumptions.

Vacuity/junk checks: finite constants and the constants of both infinities satisfy the guarded inequality. The function -x² fails at -1,1 and t=1/2. The function equal to bottom at zero and top elsewhere is indeed allowed; it explains why the later CvxClass must add its no-partial-bottom convention. The arithmetic 0*infinity=0 makes endpoint identities valid, and the guards prevent relying on EReal's chosen value of top+bottom. No derivative, integral or division is used. The source page was inspected visually; its wording is direct evidence for the citation correction.

Mechanical check: `mfg.py coherence` printed no warning for this note, and no argument-free Prop warning for its closure. These definitions do not assert an existence theorem or hide a weaker challenge target. No build was needed or run. The compact-support, scalar-duality and L¹ weak-compactness traps do not enter; finite-dimensional real carriers provide all required completeness where norms or duality occur.

Verdict: PASS
