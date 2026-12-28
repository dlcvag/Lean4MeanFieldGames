# Fidelity comparison: Box-C1-Poincare-Face

Auditor: codex.

## Source premises reconstructed before reading the note or Lean

Brezis, literature/books/foundations/Brezis2011.pdf, §8.3, Proposition 8.13, printed pp. 217–218 (PDF 232–233): fix 1 ≤ p < ∞ (the standing definition of W₀¹ᵖ explicitly excludes infinity), and a bounded open interval I=(a,b), a<b. There exists C depending on interval length, independent of u, bounding the W¹ᵖ norm of every u∈W₀¹ᵖ(I) by its derivative Lᵖ norm. The preceding characterization says these functions vanish at both endpoints. The proof uses only u(a)=0, writes u(x)=∫ₐˣu′, and applies Hölder. Real-valued continuous representatives and one-dimensional Lebesgue measure are understood. The printed theorem is neither a box theorem nor an infinity-endpoint assertion.

This reconstruction was written before opening the note body, target Lean, or challenge; only citation locators were consulted beforehand.

Verdict: PASS — the one-face C¹ estimate is correctly labeled, has the stated uniform constant, and includes all valid exponent endpoints.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| `n : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Ambient dimension is n+1; n=0 is the one-dimensional case. |
| `a : Fin (n+1) → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Lower corner of the closed coordinate box. |
| `b : Fin (n+1) → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Upper corner; the source does not print this box formula. |
| `hab : a ≤ b` (called `hle` in Poincaré) | ruled (plan.md, section 7, Restricted statements and project lemmas) | Every coordinate interval is ordered; zero transverse widths are admitted. |
| `i : Fin (n+1)` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Chosen normal coordinate; positive ambient dimension is built in. |
| `p : ℝ≥0∞` | typing | Extended exponent represents finite p and infinity. |
| `hp : 1 ≤ p` | ruled (pending_decisions.md, R12; docs/SPEC_CHANGES.md, 7 December 2026) | Finite range from source, infinity included under the recorded endpoint ruling. |
| `u : (Fin (n+1) → ℝ) → ℝ` | standing | Scalar real function, represented in finite coordinate space. |
| `hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Explicit ambient C¹ restriction, disclosed in title and Statement. |
| `x` in `hu` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Every box point, including boundary points. |
| `x ∈ Icc a b` in `hu` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Only the box is required to have neighborhood C¹ regularity. |
| `hu_face : ∀ x ∈ Qᵢ, u (i.insertNth (a i) x) = 0` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Vanishing on exactly one lower face; justified by the source proof, not its two-endpoint theorem. |
| `x : Fin n → ℝ` in `hu_face` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Every transverse point is tested. |
| `x ∈ Qᵢ` in `hu_face` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Precisely the omitted-coordinate box. |
| `x : Fin (n+1) → ℝ` in the derivative norm | typing | Volume variable; no additional hypothesis. |

## Source against note; note against Lean

The title and Statement explicitly restrict to C¹ functions on a box vanishing on one face; the `project-lemma` tag and Fidelity explain that Brezis proves a W₀¹ᵖ interval theorem for the full Sobolev norm. In particular, replacing two zero endpoints by one zero face is not falsely attributed to the printed theorem: it is derived from its proof. Infinity is correctly identified as an extension. The note claims only a function Lᵖ estimate with constant ℓᵢ.

The target in `lean/AnalysisBase/Sobolev/BoxPoincare.lean:889` and challenge at `Challenges/AnalysisBase/Sobolev/BoxPoincare.lean:30` imposes no positive-width hypothesis and no upper-face condition. Its `hu_face` is genuinely pointwise on the parametrized lower face. Ambient neighborhood C¹ at every Q point is equivalent here to being C¹ on an open neighborhood of Q: the local neighborhoods can be united. The derivative is the selected coordinate derivative, not a gradient norm. The prose's one-based coordinate labels and Lean's zero-based `Fin` index are merely reindexing.

## Independent proof and constant dependence

For ℓᵢ>0, FTC from the zero lower endpoint gives |u(r,y)|≤∫ₐʳ|∂ᵢu(q,y)|dq. For finite p≥1, Hölder bounds its pth power by ℓᵢ^(p−1) times the line integral of |∂ᵢu|ᵖ; integrating r contributes another factor ℓᵢ. Fubini and the pth root give ℓᵢ‖∂ᵢu‖ₚ. At infinity, FTC gives the same result using the pointwise supremum of the continuous derivative, equal to its essential supremum on a nondegenerate box. The constant is exactly the selected width; it is uniform in u,p,dimension and the remaining side lengths. No witness or hidden graph hypothesis carries the conclusion.

## Definitions, nonvacuity, endpoints and junk values

There are no project-defined bundles. C¹ regularity guarantees genuine and continuous `fderiv`; compactness gives finite norms. When any side is zero, the ambient box is Lebesgue null (dimension n+1≥1), so both norms are zero, as the note says. At zero selected width the factor is zero and no inverse occurs. This is an explicitly included degenerate case, not the sole case of the theorem. For n=0 the result reduces to the interval estimate.

On [0,1]^(n+1), u(x)=xᵢ has the required zero lower face, derivative 1, and a nonzero left norm. A constant nonzero function would fail the face hypothesis, showing the anchoring is substantive. Support inside a domain is not being inferred from restricted measure: no compact-support claim is used. The endpoint proof needs neither density in W¹∞ nor weak compactness in L¹.

## Mechanical checks and scope of review

The current export was checked against the source tree. The production and challenge exported signatures are identical. `mfg.py coherence` reported no warning or problem for this note; in particular its statement closure contains no argument-free project `Prop`. Its two global failures concern only stale built book editions. The global upstream-note backlog is not a hypothesis of this theorem. No comparison by another system was opened, and no audit record or build was made.

Known traps checked: the target is scalar real, so no missing Banach/Radon–Nikodym assumption; it asserts neither dual representation at infinity nor weak subsequence compactness at one. The whole-space test/support issues are addressed above. `mfg.py audit-form` is the final syntax/form check, not mathematical evidence.
