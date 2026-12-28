# Fidelity comparison: Maximal-Monotone-Dense-Closed-Resolvent

Auditor: codex. Sources and premises recorded before opening the Lean declaration or challenge; no other comparison consulted.

## Source reconstruction (premises first)

Brezis, literature/books/foundations/Brezis2011.pdf, §7.1, Proposition 7.1, pp.181–182. For every real Hilbert space H and unbounded linear A:D(A)⊆H→H, assume (Av,v)≥0 for all domain vectors and surjectivity of I+A onto H. Conclude D(A) dense, graph(A) closed, and for every real λ>0, I+λA bijective from D(A) onto H, with its inverse a bounded linear map H→H of operator norm at most 1. The inverse range lies in D(A). No density/closedness premises, finite dimensionality, self-adjointness, or lower bound λ≥1 are allowed. The resolvent depends on A and λ, the bound 1 does not.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe u | typing | Carrier universe. |
| H : Type u | source | Real Hilbert space. |
| NormedAddCommGroup H | standing | Hilbert additive/norm structure. |
| InnerProductSpace ℝ H | standing | Real inner product. |
| CompleteSpace H | standing | Hilbert completeness, used in surjectivity for all λ. |
| A : H →ₗ.[ℝ] H | source | Partially defined linear operator. |
| A.domain : Submodule ℝ H | source | Linear domain, not assumed dense or closed. |
| A.toFun and its addition/scalar laws | source | Linear function on the domain. |
| hA : IsMaximalMonotoneLinear A | source | Source maximal monotonicity. |
| hA first conjunct: IsMonotoneLinear A | source | Nonnegative inner product on the domain. |
| v : A.domain in monotonicity | source | Every domain vector. |
| 0 ≤ inner (A v) v | source | Source monotonicity condition. |
| f : H in hA | source | Every right-hand side for I+A. |
| ∃ u : A.domain in hA | source | A solution in the domain. |
| u + A u = f in hA | source | Surjectivity at λ=1. |
| λ : ℝ in the conclusion | source | Every resolvent parameter. |
| 0 < λ | source | Positive parameter range. |
| u : A.domain in the bijection and left-inverse clause | source | Every input in D(A). |
| f : H in the right-inverse clause | source | Every ambient right-hand side. |
| ∃ u : A.domain in the right-inverse clause | source | The resolvent value belongs to the actual domain. |
| J : H →L[ℝ] H in monotoneResolvent's definition | source | Candidate bounded linear inverse. |
| Additivity, scalar-linearity and continuity of J | source | Meaning of bounded linear operator on H. |
| u : A.domain and left-inverse equation in the choice guard | source | Defines the inverse rather than assuming the theorem. |
| f : H, ∃ u : A.domain and right-inverse equation in the guard | source | Characterizes the inverse's range and surjectivity. |
| 0 < λ in the choice guard | source | Same positive-parameter convention. |

The complete project closure is `IsMonotoneLinear`, `IsMaximalMonotoneLinear`, and `monotoneResolvent`; their clauses are listed. In particular the choice guard is inside a definition, not a further theorem hypothesis. No density/closedness field or argument-free Prop is hidden in A.

## Source → note → Lean

The actual theorem at `lean/AnalysisBase/Monotone/MaximalMonotoneLinear.lean:222` asserts all three conclusions of Proposition 7.1, exactly as printed in the note. `Dense ↑A.domain` is ambient density. `A.IsClosed` refers to the graph in H×H, not closedness of the domain. Part (c) has `Function.Bijective` on the domain subtype, both inverse conditions, and the operator norm bound. There is no challenge, as requested. The note's explanation of why it lacks a challenge is stale after definitions moved to Spec; this is a locator/workflow issue, not a mathematical hypothesis.

Independent proof sketch: orthogonality to D(A), combined with solvability of v+Av=f, gives ‖v‖²≤0 and then f=0, proving density. Monotonicity yields ‖u−v‖≤‖(I+λA)u−(I+λA)v‖ for positive λ. At λ=1 the inverse is everywhere defined, linear and contractive. If I+λ₀A is surjective, solving I+λA reduces to the contraction u↦J_{λ₀}[(λ₀/λ)f+(1−λ₀/λ)u] for λ>λ₀/2; dyadic iteration covers all positive λ. Completeness ensures the fixed point. Finally the graph is the zero set of the continuous map (u,v)↦J₁(u+v)−u. This proves the full source proposition, with no stronger assumptions.

## Resolvent definition and junk-value check

`monotoneResolvent` at `lean/AnalysisBase/Spec/Monotone/Linear.lean:57` selects a continuous linear J satisfying the two inverse equations when λ>0 and such a J exists, and is zero otherwise. **Body: PASS on the theorem's domain; carrier/type: PASS (bounded linear H→H); representative independence: PASS (only actual domain values); characterization: PASS (both inverse equations); arbitrary choice: PASS under these hypotheses.** Uniqueness follows since any right-inverse value is a solution of the injective I+λA, so two candidate J agree on every f. The proof sketch above establishes existence, hence the else branch is unreachable. Independently, the theorem's explicit bijection and inverse conclusions prevent a bare norm inequality about a fallback zero map from passing as the result. Even without inspecting its proof, the statement itself certifies the inverse role.

The inverse depends on A and λ. The norm bound 1 is uniform over λ, A and H. No hidden chosen constant appears. A=0 on H gives Jλ=Id; A=Id gives Jλ=(1+λ)⁻¹Id, with positive denominator. These witnesses also check domain density and closed graph. H={0} is legitimately trivial. There is no Bochner integral, fderiv default, compact-support or L∞ duality issue, nor a claim of L¹ weak compactness. The statement is readable and includes the whole proposition rather than just contraction of a possibly meaningless operator.

Verdict: PASS — the full density, closed-graph and resolvent proposition is stated with its proper Hilbert assumptions and explicit safeguards against a fallback inverse.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.
