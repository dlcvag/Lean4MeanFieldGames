# Fidelity comparison: Isaacs-Hamiltonians-Lipschitz

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter3-HJ.tex`, Chapter 3, with bibliography key `tranHamiltonJacobiEquationsTheory2021` (Tran, AMS GSM 213, 2021). The source was read from the main checkout's literature directory because this worktree has no literature directory. All statements use finite-dimensional Euclidean space R^n, the Euclidean norm and inner product.

Section 3.1 Settings fixes T>0, nonempty compact metric control spaces A,B, continuous f:R^n×A×B→R^n and h:R^n×A×B→R, uniformly bounded and uniformly Lipschitz in x, and bounded Lipschitz g:R^n→R. Bounds are uniform over every x,a,b and every pair x,y, with some positive constant depending on the data. Controls on [t,T] are measurable and identified a.e.; strategies are nonanticipating for a.e. agreement on each prefix [t,s). The unique absolutely continuous trajectory solves y'=f(y,a,b), y(t)=x. Payoff is the genuine integral of h plus g(y(T)). V=inf_beta sup_a payoff; U=sup_alpha inf_b payoff. All x and relevant t are quantified, with terminal values supplied by continuity.

The lemma preceding `thm:value functions games` asserts existence of one C>0, before quantifying x,y,p,q, bounding both momentum differences by C|p-q| and both spatial differences by C(1+|p|)|x-y|; also H^-≤H^+ pointwise. C depends on f,h bounds, not on x,y,p,q.

## Binder and hypothesis inventory

The table includes every project-defined data-bundle field; quantifiers inside the shared predicates are expanded below as well. No field is treated as an opaque certificate.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| Universe level for A | typing |
| Universe level for B | typing |
| `A : Type*` | source |
| `B : Type*` | source |
| `[TopologicalSpace A]` | ruled (plan.md section 14; metric-free compact extrema estimate, proof sketch below) |
| `[CompactSpace A]` | source |
| `[Nonempty A]` | standing |
| `[TopologicalSpace B]` | ruled (plan.md section 14; metric-free compact extrema estimate, proof sketch below) |
| `[CompactSpace B]` | source |
| `[Nonempty B]` | standing |
| `C : ℝ` | source |
| `hC : 0 ≤ C` | source |
| `f : ℝⁿ → A → B → ℝⁿ` | source |
| `h : ℝⁿ → A → B → ℝ` | source |
| `hf_cont`: joint continuity of f | source |
| Universal `z` in `hf_cont` | source |
| `hf_bdd`: uniform bound on f | source |
| Universal `x` in `hf_bdd` | source |
| Universal `a` in `hf_bdd` | source |
| Universal `b` in `hf_bdd` | source |
| `hf_lip`: uniform spatial Lipschitz bound on f | source |
| Universal `x` in `hf_lip` | source |
| Universal `y` in `hf_lip` | source |
| Universal `a` in `hf_lip` | source |
| Universal `b` in `hf_lip` | source |
| `hh_cont`: joint continuity of h | source |
| Universal `z` in `hh_cont` | source |
| `_hh_bdd`: uniform bound on h | source |
| Universal `x` in `_hh_bdd` | source |
| Universal `a` in `_hh_bdd` | source |
| Universal `b` in `_hh_bdd` | source |
| `hh_lip`: uniform spatial Lipschitz bound on h | source |
| Universal `x` in `hh_lip` | source |
| Universal `y` in `hh_lip` | source |
| Universal `a` in `hh_lip` | source |
| Universal `b` in `hh_lip` | source |
| Universal `x` in the lower momentum estimate | source |
| Universal `p` in the lower momentum estimate | source |
| Universal `q` in the lower momentum estimate | source |
| Universal `x` in the lower spatial estimate | source |
| Universal `y` in the lower spatial estimate | source |
| Universal `p` in the lower spatial estimate | source |
| Universal `x` in the upper momentum estimate | source |
| Universal `p` in the upper momentum estimate | source |
| Universal `q` in the upper momentum estimate | source |
| Universal `x` in the upper spatial estimate | source |
| Universal `y` in the upper spatial estimate | source |
| Universal `p` in the upper spatial estimate | source |
| Universal `x` in the Hamiltonian order | source |
| Universal `p` in the Hamiltonian order | source |
| Extremum index `a : A` in each Hamiltonian | source |
| Extremum index `b : B` in each Hamiltonian | source |

Verdict: PASS — the two estimates and the minimax inequality have the correct uniform quantifiers and constant, with a valid metric-free control-space generalization.

## Source against note; note against Lean

Lemma 3.3 (`chapter3-HJ.tex:153`) gives both estimates for H^- and H^+ and H^-≤H^+. The source merely asserts existence of a positive constant; the note strengthens this to the given nonnegative bound C on f,h. That precise constant works. Terminal payoff g and the time horizon are irrelevant and appropriately absent.

The note’s Statement and `lean/PDEBase/HamiltonJacobi/IsaacsHamiltonians.lean:252` agree with the challenge in `Challenges/PDEBase/HamiltonJacobi/IsaacsHamiltonians.lean`. The five conjuncts are lower momentum, lower space, upper momentum, upper space, and pointwise order. Spatial growth is C(1+‖p‖), not a falsely uniform spatial constant. The parameter C precedes all x,y,p,q, and is the same in all clauses. No existential witness can depend on x or momentum. Each explicit hypothesis is listed separately; there is no project-defined bundled hypothesis.

## Independent proof of the generalized setting

For F(x,p,a,b)=f(x,a,b)·p+h(x,a,b), Cauchy–Schwarz gives |F(x,p,a,b)-F(x,q,a,b)|≤C‖p-q‖. The triangle inequality gives |F(x,p,a,b)-F(y,p,a,b)|≤C‖x-y‖‖p‖+C‖x-y‖. Uniform pointwise difference bounds survive taking either supremum or infimum, so both nested extrema have those same estimates. No metric on A or B enters: a continuous real-valued function on compact A×B has bounded image; its optimized value in either parameter is continuous by a finite-subcover argument, and the extrema are attained. Nonemptiness prevents empty ranges. This readable generality serves the shared extrema library used for the Isaacs equations and closed-ball representation games, within `plan.md` section 14.

For each a,b, inf_b F(a,b)≤F(a,b)≤sup_a F(a,b). Holding a fixed and taking infimum over b on the right, then supremum over a, proves H^-≤H^+. The needed bounds are available. This argument does not assume a saddle point, minimax equality or convexity.

## Nonvacuity, junk values, readability and weak targets

Singleton A,B with f=h=0,C=0 satisfies all hypotheses, as does the two-dimensional example with C=√2. The zero endpoint of C is valid by the same estimates. Dimension zero is also harmless. Joint continuity on compact controls supplies bounded ranges for every fixed x,p; the uniform data bounds alternatively give |F|≤C(1+‖p‖). All conditional extrema are genuine. `_hh_bdd` is unused by the proof but is an actual source assumption, not an excess premise. There is no derivative, integral or division and no arbitrary selected optimizer. Explicit Euclidean vectors prevent a target-space completeness or duality trap. No support, L∞ duality or weak-L1 compactness assertion enters. All three parts of the source lemma are represented, with no weak-target substitution; no relevant source misprint is recorded.

## Mechanical check and limits

`mfg.py coherence` completed with 1173 notes, 0 problems, and no mechanical warnings, including no nullary Prop warning. It reported 448 upstream declarations lacking notes project-wide, without a warning for these statements. No other system’s comparison was read. Source, definitions and challenge signatures were inspected; this audit does not claim a new build or kernel replay. The final comparison is checked with `mfg.py audit-form`.
