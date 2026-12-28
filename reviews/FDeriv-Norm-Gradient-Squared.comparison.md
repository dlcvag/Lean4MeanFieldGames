# Fidelity comparison: derivative of the squared gradient norm

Auditor: codex. Date: 2026-11-24.

## Source premises recorded before reading the note body or Lean

Gomes–Pimentel–Voskanyan, *Regularity Theory for Mean-Field Game Systems*, §3.3,
Lemma 3.10 and its proof, pp.25–26 (`literature/books/GomesPimentelVoskanyan2016.pdf`),
sets v=|Du|² for a C³ real function u on the d-dimensional torus and states in the
proof that Dv=2D²u Du. V∈C¹ and p>1 belong to the surrounding integral estimate;
they do not occur in this differential identity. For every such u and every point,
the identity holds; in differential form it sends a direction h to
2〈Du,D(Du)h〉. It is local Euclidean calculus on periodic representatives, has no
existential constants, and needs only two continuous derivatives near the point.
This last observation is my independent calculus observation, not an assertion
that the source prints a separate local C² theorem.

## Source against note; note against Lean

The canonical `GPV` citation resolves to the supplied book. The identity was
confirmed visually on printed p.26. The note accurately states the local C²
identity, rather than claiming the surrounding integral estimate. Its Fidelity
paragraph calls the source function C∞; the actual Lemma 3.10 assumes C³.
That descriptive overstatement does not alter the result: the note openly gives
its weaker C² assumption, which suffices independently.

The declaration at `lean/PDEBase/HamiltonJacobi/BochnerIdentity.lean:76` and the
challenge at `Challenges/PDEBase/HamiltonJacobi/BochnerIdentity.lean:24` have the
same binders and conclusion. `fderiv ℝ (fderiv ℝ u) x` is a continuous bilinear
Hessian; evaluating its first slot at `gradient u x` yields the linear functional
in the Statement. Symmetry under the C² hypothesis justifies swapping the
variation direction and gradient; no matrix-transpose convention is hidden.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | plan.md section 14, concrete Euclidean calculus, with the zero-dimensional extension checked below. |
| `u : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | plan.md section 14, local Euclidean representative of the source's periodic function; locality is proved below. |
| `x : EuclideanSpace ℝ (Fin d)` | source | Arbitrary point in the pointwise identity. |
| `hu : ContDiffAt ℝ 2 u x` | ruled | plan.md section 14, calculus with the regularity actually needed; independent C² proof below. |
| `y` bound in the function being differentiated | typing | Function argument, not a further assumption. |
| Direction `ξ` in the linear functional after expansion | source | Equality of differentials means equality on every direction. |

No project-defined structure or bundle occurs. There are no assumptions involving
V, the Hamilton–Jacobi equation, or an exponent: those belong to the larger source
estimate, not this separately identifiable differential identity.

## Independent proof and semantic checks

Use the local C² germ at x. The gradient map is differentiable and
D(∇u)(x)h is the Hessian operator applied to h. Differentiating its squared norm
gives 2〈∇u(x),D(∇u)(x)h〉 = 2D²u(x)(h,∇u(x)). Schwarz symmetry gives the
published order 2D²u(x)(∇u(x),h). This proves the local Euclidean generalization
without periodicity or third derivatives. For d=0 the unique linear functional
and both sides are zero. The identified uses are the neighboring Bochner and
Bernstein pointwise identities, where local calculus is sufficient.

Vacuity: u(x)=‖x‖²/2 satisfies the premises and gives derivative h↦2〈x,h〉.
Junk values: `ContDiffAt ℝ 2` guarantees genuine first and second derivatives,
and differentiability of the gradient nearby; `HasFDerivAt` asserts a genuine
limit for the squared norm. There are no integrals or divisions. The coefficient
2 is universal; the derivative depends only on the first two derivatives of u
at x and not on a selected basis or witness. All objects are actual functions,
with no representative ambiguity or arbitrary choice affecting their value.

Readability and target strength are satisfactory: the theorem proves
both differentiability and its exact derivative, rather than a bare equality
between potentially junk derivatives. This is the stated source identity, not
a replacement for the entire integral Bernstein estimate. None of the compact
support, L∞ dual, missing vector-space assumptions, or L¹ weak subsequence traps
occurs in this finite-dimensional local calculus assertion.

## Mechanical warnings and verdict

`mfg.py coherence` without `--write` reported no warning for this declaration and
no zero-argument Prop warning. Its two failures concern stale generated book
editions; the GPSM15/16 task warnings and global upstream-note count are unrelated.
No compilation or audit-recording command was run.

Verdict: PASS
The note, challenge and implementation agree, and the local C² version is a valid
section-14 generalization of the explicitly printed differential identity. The
source's actual C³ regularity is recorded above to correct the Fidelity prose.
