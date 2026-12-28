# Fidelity comparison: Potential-Perspective-Functional

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

Gomes–Ricciardi final_version.tex, legtransH and def:M (455–460, 493–505): L_paper(v)=H*(−v), and the action density is m L_paper(w/m)=m H*(−w/m) when m>0. At m=0,w≠0 it is +∞; at m=0,w=0 it is zero. Densities are nonnegative, and extension to m<0 by +∞ enforces that constraint. Quantify over every flux w and density m. This explicit convention must not be confused with the closed perspective of an arbitrary nonsuperlinear L, whose recession value can be finite at nonzero flux.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| E : Type* | typing | Flux carrier. |
| NormedAddCommGroup E | ruled | plan.md section 14 normed-space formulation; formula needs only zero and scalar multiplication, as checked below. |
| NormedSpace ℝ E | ruled | plan.md section 14 allows this reusable convex-analysis operation; no geometric theorem is generalized. |
| L : E → EReal | source | Conjugate-cost input, generalized to an arbitrary pointwise function. |
| m : ℝ | source | Density, including the constraint extension at nonpositive values. |
| w : E | source | Flux. |
| 0 < m | source | Positive-density branch. |
| m = 0 ∧ w = 0 | source | Exact vacuum branch specified in the source convention. |

## Comparison and checks

Note → Lean: `MFG/Spec/Potential/Basic.lean:48` has exactly three branches: positive m gives `(m:EReal) * L (-m⁻¹ • w)`; zero m and zero w gives 0; all other cases give +∞. The inverse is not used at m=0. There are no bundled hypotheses or hidden convexity/regularity clauses.

Source → note requires translating conventions. In the local Gomes–Ricciardi `final_version.tex`, `legtransH` defines L_paper(v)=H*(−v), and `def:M` uses m L_paper(w/m). Consequently its positive-density action is exactly m H*(−w/m), the project's perspective applied to its positive conjugate `hamiltonianLagrangian H`. The zero-density convention is explicit just after `def:M`. Thus the composite cost matches. The note's claimed source notation Ψ_H, L_H and Definition 2.4 was not found in this local manuscript; that citation description should be corrected. This pass concerns the explicitly stated cost formula, not the separate standalone identification of the paper's L with H* (which fails in the Hamiltonian-Lagrangian comparison).

- Body: PASS, including the flux minus sign and vacuum endpoints.
- Carrier/type: PASS. Section 14 proof: the piecewise operation is well defined on any real normed space; on m>0 a finite strictly positive scalar multiplies an extended real, without an indeterminate 0·∞. Specializing E to ℝᵈ and L to H* gives exactly the paper's action. This reusable operation is used in the stated Fenchel-defect results.
- Representatives: PASS for pointwise inputs. No a.e. equivalence class or optimizer is selected.
- Characterization: PASS as the particular piecewise extension printed in the Statement. This is not a claim to be the lower-semicontinuous closed perspective for every arbitrary L. For example L≡0 has recession value 0 at nonzero w, while this definition assigns +∞ at (0,w); no closedness theorem for arbitrary L is asserted.
- Arbitrary choice/junk: PASS. The vacuum values deliberately encode the source constraint. For negative m the +∞ branch is the constraint extension; −∞ inputs to L remain −∞ at positive m, not a finite fallback.

For H(p)=‖p‖²/2 and m>0 this gives ‖w‖²/(2m), plus the stated vacuum convention. It is finite on many inputs and never claims that every extended-real input produces a proper convex functional. No integral or compactness assertion is hidden.

Verdict: PASS

## Mechanical checks

`mfg.py coherence` emitted no warning for this statement, including no argument-free `Prop` in its closure. It reported stale generated book editions and unrelated task warnings. Those files were not changed. This is a fidelity audit from source and declarations, not a new build or audit record.
