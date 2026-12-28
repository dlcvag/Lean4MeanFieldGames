# Fidelity comparison: Box-C1-Slice-Holder

Auditor: codex.

## Source premises reconstructed before reading the note or Lean

Brezis, literature/books/foundations/Brezis2011.pdf, Theorem 8.8, proof of (6), printed p. 213 (PDF 228): on a bounded interval I, for 1<p≤∞ and u∈W¹ᵖ(I), its continuous representative satisfies |u(x)-u(y)| ≤ ‖u′‖ₚ |x-y|^(1-1/p) for every x,y∈I. This gives compact embedding of the unit ball into C(cl I). The preceding fundamental theorem supplies the integral identity; p=∞ gives exponent 1. Evans, literature/books/foundations/Evans2010.pdf, §5.5 Theorem 2, printed pp. 273 onward: under bounded C¹-domain and 1≤p<∞ standing assumptions, W₀¹ᵖ is exactly the kernel of the trace; the converse uses a half-space argument. Neither source prints an Lᵖ transverse-slice inequality on a coordinate box; any such statement needs an independent derivation.

This reconstruction was written before opening the note body, target Lean, or challenge; only citation locators were consulted beforehand.

Verdict: PASS — the C¹ slice-increment estimate, its p=1 convention, and its infinity endpoint faithfully match the disclosed project lemma.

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
| `s : ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) | First slice height. |
| `t : ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Second slice height; no ordering assumed. |
| `hs : s ∈ Icc (a i) (b i)` | ruled (plan.md, section 7, Restricted statements and project lemmas) | First slice lies inside the selected interval. |
| `ht : t ∈ Icc (a i) (b i)` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Second slice lies inside the selected interval. |
| `y : Fin n → ℝ` in the slice difference | typing | Transverse integration variable. |
| `x : Fin (n+1) → ℝ` in the derivative norm | typing | Volume integration variable. |

## Source against note; note against Lean

In addition to the premises above, Brezis Theorem 8.2 and Remark 5 (printed p. 204, PDF 219), with Lemmas 8.1–8.2 (pp. 204–205), were checked: they give the continuous representative and integral identity for 1≤p≤∞. Evans's proof step on printed p. 274 (PDF 289) is a zero-trace half-space estimate at almost every height with a full-gradient bound. The note distinguishes all of this from its every-height, selected-partial, constant-one box statement, carries `project-lemma`, and makes no false claim to build Sobolev representatives or a trace operator.

Read `lean/AnalysisBase/Sobolev/BoxTrace.lean:660` and `Challenges/AnalysisBase/Sobolev/BoxTrace.lean:31`. The norm of the difference of two functions on the transverse box, the full-box derivative norm, unordered s,t, and exponent `1 - p.toReal⁻¹` agree with the note. No extra `p ≠ ⊤`, positive-side, zero-face or compact-support assumption remains.

## Independent proof and constant dependence

For each y, FTC and Hölder on the interval between s,t give
|u(s,y)−u(t,y)|ᵖ ≤ |s−t|^(p−1)∫_[min(s,t),max(s,t)] |∂ᵢu(r,y)|ᵖdr
for finite p≥1, with the coincident-height case handled directly. Integrate in y, enlarge the derivative integral to Q, and take the pth root. At infinity FTC bounds the increment by |s−t| times the maximum continuous derivative on Q. When Q is nondegenerate that maximum equals its essential supremum. If a transverse side degenerates the left measure is zero; if the selected side degenerates, s=t and the left function vanishes. Thus the universal multiplicative constant is 1; the only geometric factor is separation, not u or the unused widths.

## Definitions, nonvacuity, endpoints and junk values

No project definition is used. Compactness and ambient C¹ regularity guarantee finite norms and genuine, continuous coordinate derivatives. On the unit interval (n=0), u(r)=r, s=0,t=1 gives equality for all p, including infinity, so the assertion has nontrivial instances. For p=1 the factor is 1 even at s=t by 0^0=1, explicitly disclosed in the Statement; it gives no positive Hölder exponent, also disclosed. For infinity the factor is |s−t|, since the encoded reciprocal exponent is 0. For n=0 transverse volume is mass one, not zero. The proof-idea paragraph's positive-volume argument must split off a zero selected side before invoking full support; the Statement and Lean do handle that case correctly. No mathematical counterexample results from that abbreviated proof explanation.

## Mechanical checks and scope of review

The current export was checked against the source tree. The production and challenge exported signatures are identical. `mfg.py coherence` reported no warning or problem for this note; in particular its statement closure contains no argument-free project `Prop`. Its two global failures concern only stale built book editions. The global upstream-note backlog is not a hypothesis of this theorem. No comparison by another system was opened, and no audit record or build was made.

Known traps checked: the target is scalar real, so no missing Banach/Radon–Nikodym assumption; it asserts neither dual representation at infinity nor weak subsequence compactness at one. The whole-space test/support issues are addressed above. `mfg.py audit-form` is the final syntax/form check, not mathematical evidence.
