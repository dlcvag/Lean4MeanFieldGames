# Fidelity comparison: Lipschitz-Hamiltonian-Max-Min

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter3-HJ.tex`, Chapter 3, with bibliography key `tranHamiltonJacobiEquationsTheory2021` (Tran, AMS GSM 213, 2021). The source was read from the main checkout's literature directory because this worktree has no literature directory. All statements use finite-dimensional Euclidean space R^n, the Euclidean norm and inner product.

Section 3.2 assumes a common C>0: |H(x,0)|≤C and |H(x,p)-H(y,q)|≤C(|x-y|+|p-q|) for every x,y,p,q; H is uniformly coercive in p. Terminal g (or initial u0) is bounded Lipschitz with sup norm plus gradient bound ≤C. The unique solution u is Lipschitz on the closed time strip. Choose any R>0 bounding its spatial gradient throughout that strip, and let A be the closed radius-R ball and B the closed unit ball. The game has f=Cb. Terminal running payoff is H(x,a)-C a·b; initial running payoff is -H(x,a)-C a·b, evaluated at starting time T-t. The source states the formulas for all x and 0<t<T. No optimal strategy is asserted to exist.

Lemma `lem:H-max-min` assumes the displayed H conditions, fixes R>0, and for every x and every p in the closed radius-R ball asserts H(x,p)=max_a min_b(H(x,a)+C(p-a)·b). Equality is asserted at the boundary as well as inside. The proof uses momentum Lipschitz continuity and C≥0: the inner minimum is H(x,a)-C|p-a| and the outer maximum is achieved at a=p.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `C : ℝ` | source |
| `R : ℝ` | source |
| `hC : 0 ≤ C` | source |
| `hR : 0 ≤ R` | source |
| `H : ℝⁿ → ℝⁿ → ℝ` | source |
| `hLip : ∀ x p q, abs(H(x,p)-H(x,q)) ≤ C‖p-q‖` | source |
| `x` in hLip | source |
| `p` in hLip | source |
| `q` in hLip | source |
| State `x : ℝⁿ` | source |
| Momentum `p : ℝⁿ` | source |
| `hp : p ∈ closedBall 0 R` | source |
| Outer control `a : closedBall 0 R` and its radius condition | source |
| Inner control `b : closedBall 0 1` and its radius condition | source |

Verdict: PASS — the disclosed sup-inf identity is correct under momentum Lipschitz continuity alone, including zero radius and zero Lipschitz constant.

## Source against note; note against Lean

The source is Lemma 3.10, `chapter3-HJ.tex:548`. The note accurately reports that the displayed source hypotheses also contain bounded H(x,0), joint Lipschitz continuity and coercivity, although its proof only uses momentum Lipschitz continuity. The weaker hypotheses strengthen the identity. The title and Statement explicitly say sup-inf; Fidelity says the Lean conclusion does not separately assert attainment. That disclosed difference is acceptable under `plan.md` section 7, rather than claiming an extra formalized witness.

The full target at `lean/PDEBase/HamiltonJacobi/IsaacsHamiltonians.lean:415` is copied in `Challenges/PDEBase/HamiltonJacobi/IsaacsHamiltonians.lean`: it has `hp : p ∈ closedBall 0 R`, an outer supremum over the radius-R subtype and an inner infimum over the unit-ball subtype. It uses `C * inner (p-a) b` with the correct sign. No unbounded momentum is included and the sphere boundary is retained. No project bundle is used.

Independent proof of the generalization: Cauchy–Schwarz gives inner payoff ≥H(x,a)-C‖p-a‖. When p≠a choose b=-(p-a)/‖p-a‖, in the unit ball; when p=a use b=0, avoiding division by zero. Thus the infimum equals that expression. The Lipschitz bound makes it ≤H(x,p) for every a, while a=p is available by hp and attains H(x,p). These same witnesses prove mathematical attainment even though the formal target asks only for equality. No x-regularity, origin bound or coercivity is used. This is a useful Euclidean statement for both representation formulas, consistent with `plan.md` section 14.

## Constants, vacuity, definitions and traps

C is the single supplied bound, uniform in x,p,q; R is chosen before x,p. There are no existential constants in the conclusion. If attainment is reconstructed, the outer witness is p and the inner witness depends only on p,a (with the zero case as above). No dependence on unknown extrema is smuggled into the assumptions.

H(x,p)=‖p‖, C=1 is a witness; H=0,C=0 and R=0 also work. Both control balls are nonempty. The explicit lower bound on the inner payoff and upper bound H(x,p) on the optimized outer family ensure both conditional extrema are genuine. Dimension zero is harmless. There are no derivative or integral junk values. The only division in the proof sketch is separated from its zero case. The claim is the full value identity advertised by the title, with the separate attainment omission disclosed; no support, L∞ duality or L1 compactness trap appears.

## Mechanical check and limits

`mfg.py coherence` completed with 1173 notes, 0 problems, and no mechanical warnings (including no nullary Prop warning for these declarations). It reported 448 upstream declarations lacking notes project-wide, without a statement-specific warning. This is a source/statement audit, not a fresh kernel replay. No other system’s comparison was read. The final comparison is checked with `mfg.py audit-form`.
