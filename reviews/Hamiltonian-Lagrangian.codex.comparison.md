# Fidelity comparison — Hamiltonian-Lagrangian

Auditor: codex. Date: 2026-11-30.

## Source premises (recorded before opening Lean or challenges)

Source: literature/papers/GomesRicciardi2026/final_version.tex, formulas labelled legtransH and following sentence. Local sources were inspected directly; no other comparison was read.

For fixed x∈Ω and every p*∈Rᴺ, H*(x,p*)=sup over all p∈Rᴺ of p·p*−H(x,p), valued in R∪{+∞}. The paper separately defines L(x,p*)=H*(x,−p*). The position x is a parameter. The general conjugate formula makes sense without the later growth hypotheses; the paper’s PDE setting uses a convex, coercive Hamiltonian. Sign reversal is essential for its Lagrangian.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| E : Type u | typing |
| [NormedAddCommGroup E], general inner product space: plan.md section 14 | ruled |
| [InnerProductSpace ℝ E], general pairing setting: plan.md section 14 | ruled |
| H : E → ℝ (source x frozen as a parameter) | source |
| v : E | source |
| p : E in the supremum | source |
| conjugate: E and its normed real-space instances | typing |
| conjugate: f : E → EReal, instantiated by the finite-valued H | typing |
| conjugate: continuous functional, instantiated by innerSL ℝ v | typing |
| conjugate: x : E, supremum index | source |

## Comparison

Verdict: PASS

Source against note: the source formula labelled `legtransH` is precisely the positive Fenchel conjugate. Its next sentence defines the paper's Lagrangian using H*(x,−v). The current Statement explicitly distinguishes the two and locates the minus sign in the perspective. Thus the title's generic “Lagrangian” terminology is qualified before any source identification is made. For H(p)=(p−1)²/2, maximizing gives H*(v)=v+v²/2, so H*(1)=3/2 and the paper's L(1)=−1/2. This sign test confirms the qualification is essential and that the audited body implements the stated positive conjugate.

Note against Lean: `MFG/Spec/Potential/Basic.lean:63` abbreviates `AnalysisBase.Convex.conjugate` applied to finite-valued H and `innerSL ℝ v`. Reading `AnalysisBase/Spec/Convex/Basic.lean:35` gives the complete-lattice supremum of `(p x : EReal) − f x`. Over R, `innerSL ℝ v` evaluates as ⟨v,x⟩, so the formula agrees exactly. No project structures are used; conjugate is an unbundled definition with the binders listed above.

Independent proof for the general pairing setting (plan.md section 14): on any real inner product space, p↦⟨v,p⟩ is continuous linear by Cauchy–Schwarz; taking the EReal supremum therefore defines the conjugate evaluated at this particular dual functional. No surjectivity of the Riesz embedding, completeness, finite dimension, convexity or coercivity is needed to define it. This is reusable convex-analysis mathematics for the potential action, rather than a generalization of a PDE theorem. The Fidelity sentence saying E is “identified” with its dual should be understood as this embedding/evaluation; a surjective identification would require a Hilbert space and is neither used nor claimed in the precise Statement.

Definition checks:

- Body: PASS. Positive conjugate, with no concealed sign reversal.
- Carrier/type: PASS. EReal permits +∞, as the source does. Although EReal also contains −∞, this definition never equals −∞: p=0 gives the finite lower bound −H(0).
- Representatives: PASS. Inputs are actual vectors/functions, not quotient representatives.
- Characterization: PASS. It is the supremum over every p, not a selected candidate or lower bound. The source's position variable is frozen in H and can be reinstated by partial application.
- Arbitrary choice: PASS. Complete-lattice supremum is canonical; no selected maximizer, zero fallback or conditional-completeness junk occurs.

Non-vacuity: H(p)=‖p‖²/2 gives L(v)=‖v‖²/2 by completing the square, valid even without completeness. H=0 gives L(0)=0 and L(v)=+∞ for v≠0, since p=av makes the pairing unbounded. These test both finite and extended values. There is no improper infinity subtraction because each term subtracts finite H(p) from a finite pairing. The known derivative/integral/compact-support and L¹/L∞ traps do not arise. This is a definition, with no existential theorem constants or weakened PDE target.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 because the built book and status editions are stale. Five warnings concern unrelated task statuses, and an aggregate notice reports 392 upstream declarations without notes. No warning for this note or its target closure, including a zero-argument Prop warning, was printed. No generated file was rewritten. This was a source/signature/body audit, without a new Lean build. No other comparison or seeded-test fixture was read.
