# Fidelity comparison: GPSM15-Admissible-Exponents

Auditor: codex (OpenAI). These source premises were written before reading the requested note or Lean; no earlier comparison or audit fixture was consulted.

## Source premises and quantifiers (first pass)

Source: `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`, A1, A7–A10 and Lemma `techlemma` (lines 366–538), Section 10 (lines 1662–1895). The dimension is an integer d>2; 1+1/(d+1)<gamma<2; alpha>0. The technical lemma asserts an existential threshold alpha_{gamma,d} strictly above its displayed rational lower bound, and existence of auxiliary exponents whenever alpha is below that threshold. It does not define that threshold as the displayed rational expression.

The admissibility system in Section 10 involves 1<=beta0<d/(d-2), 0<=v<=1, theta>1; b=d(alpha+1)beta0 theta/((alpha+1)d v+theta beta0(d-2)(1-v)), and a=(alpha+1)/(1-v) (the endpoint v=1 is interpreted as infinity for the time exponent). It requires p>d/2, r=p(d(theta-1)+2)/(2p-d), (b/a)((a-alpha)/alpha)>d/2; 0<=zeta<=1, tilde-p*(tilde-r-1)/tilde-r>d/2, 1/tilde-p=(1-zeta)/((1+1/alpha)d/(d-2))+zeta/(b/alpha), and 1/tilde-r=(1-zeta)/(1+1/alpha)+zeta/(a/alpha). Further, 0<=lambda<=1, 1/(2(gamma-1)r)=lambda/gamma+(1-lambda)/F, 1/(2(gamma-1)p)=lambda/gamma+(1-lambda)/G, F/gamma=a/alpha, G/gamma=b/alpha. Both feedback exponents in `eq:7sec10` and `eq:8sec10` are strictly below one; their common factor is r*v*alpha*(1-1/theta)/(beta0*(theta-1)), multiplied respectively by (1-lambda)(gamma-1)(4*zeta-gamma*zeta)/(2-gamma) and (1-lambda)(gamma-1)(2+gamma*zeta)/gamma. All Lebesgue exponents have their analytic positive ranges, rather than allowing zero denominators interpreted as real zero. The PDE/data hypotheses of A1–A9 are not numerical binders of this admissibility system.

Verdict: FAIL — The unguarded real-domain definition admits γ=2 through division by zero; the source only defines these conditions in the subquadratic range.

The citekey `gomesTimeDependentMeanFieldGames2015` matches the registered source and the entry in `bibliography/mfgv10_nn.bib` (CPDE 40(1), 40–76, 2015). I checked the equations against the local `cpde_final.tex` labels; the published PDF was not needed to reconstruct their mathematical content. No bibliography key was invented.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification / scope |
|---|---|---|
| `d : ℝ` | source | Source dimension is an integer >2; this is a total real arithmetic parameter. |
| `γ : ℝ` | source | Source assumes 1+1/(d+1)<γ<2; this guard is missing from the public Statement. |
| `α : ℝ` | source | Source coupling exponent is positive; the predicate has no outer range guard. |
| Existential `β₀ : ℝ` | source | Section 10 auxiliary initial integrability exponent. |
| Existential `lam : ℝ` | source | Interpolation weight lambda. |
| Existential `ζ : ℝ` | source | Interpolation weight zeta. |
| Existential `υ : ℝ` | source | Interpolation weight v. |
| Existential `θ : ℝ` | source | Iteration parameter theta. |
| Existential `a : ℝ` | source | Time integrability exponent a_v. |
| Existential `b : ℝ` | source | Space integrability exponent b_v. |
| Existential `r : ℝ` | source | Drift time exponent. |
| Existential `r' : ℝ` | source | Interpolated time exponent tilde-r. |
| Existential `p : ℝ` | source | Drift space exponent. |
| Existential `p' : ℝ` | source | Interpolated space exponent tilde-p. |
| Existential `F : ℝ` | source | Gradient time exponent. |
| Existential `G : ℝ` | source | Gradient space exponent. |
| `1 ≤ β₀` | standing | Standing start of Section 10. |
| `β₀ < d/(d-2)` | standing | Standing start of Section 10. |
| `0 ≤ υ` | source | Equation (35). |
| `υ < 1` | excess | The source prints ≤1; this is the finite-real specialization, with no paper-specific ruling in docs/SPEC_CHANGES.md. |
| `1 < θ` | source | Equation (35). |
| Formula for `b` | source | Equation (36). |
| Formula for `a` | source | Equation (36). |
| `d/2 < p` | source | Equation (37). |
| Formula for `r` | source | Equation (37). |
| `d/2 < b/a*((a-α)/α)` | source | Equation (38). |
| `0 ≤ ζ` | source | Equation (39). |
| `ζ ≤ 1` | source | Equation (39). |
| `d/2 < p' * ((r'-1)/r')` | source | Equation (39). |
| Reciprocal equation for `p'` | source | Equation (40). |
| Reciprocal equation for `r'` | source | Equation (41). |
| `0 ≤ lam` | source | Equation (42). |
| `lam ≤ 1` | source | Equation (42). |
| Time interpolation identity | source | Equation (42). |
| Space interpolation identity | source | Equation (43). |
| `F/γ = a/α` | source | Equation (45). |
| `G/γ = b/α` | source | Equation (46). |
| First feedback exponent `< 1` | source | Equation (49), with denominator 2-γ. |
| Second feedback exponent `< 1` | source | Equation (50). |

## Source against note; note against Lean

The note and Lean agree on all thirteen existential real parameters and all displayed equations and inequalities, including the parentheses in (49) and (50). The source citation is correct. But the Statement quantifies over arbitrary real d,γ,α without the source's standing ranges. At γ=2, (49) uses a zero denominator. The result is a broader, totalized algebraic relation rather than the source's admissibility system. The note also replaces v≤1 by v<1; identifying the endpoint's infinity with Lean real zero is not an argument that the source excludes it. A finite-witness interpretation needs an explicit scope or justified ruling. This extra restriction is classified as excess and is a second obstacle to a PASS under the required rules.

The existential choice of β₀ is reasonable when collecting Section 10's selectable parameters; it is not evidence that the source's threshold equals the printed rational bound. No such threshold equality is part of `Admissible`, and this review does not attribute it to this definition. The draft cited in Fidelity is an agent analysis, not an author ruling authorizing every domain change.

## Exact counterexample

Take d=3, γ=2, α=1 and

(β₀,lambda,zeta,v,theta,a,b,r,tilde-r,p,tilde-p,F,G)
= (1,0,0,0,4/3,2,6,2,2,6,6,4,12).

Every conjunct of Lean `Admissible` is satisfied. The nontrivial inequalities (38) and (39) both have left side 3>d/2=3/2. The time and space identities (42), (43) are respectively 1/4=1/4 and 1/12=1/12. Both feedback products evaluate to zero; specifically (49) contains 0/(2-2), which Lean evaluates as zero. The remaining membership ranges and rational identities check directly. I verified all 20 grouped conditions by a Python standard-library `Fraction` computation implementing division by zero as zero. This is exact arithmetic, not a grid search or a claimed Lean proof.

The source forbids γ=2 and its displayed quotient is undefined there. Thus this is a concrete point accepted by the formal definition but not by the source admissibility relation. A repair may restrict the public mathematical domain to d>2, 1<γ<2, α>0 (and state how this relates to A7's narrower γ bound), or include the corresponding guards. No audited file was repaired.

## Definition verdicts and traps

- Body: FAIL as a source characterization on the note's stated arbitrary-real domain; the equations are otherwise faithfully copied in the valid finite-exponent domain.
- Carrier/type: FAIL without that domain restriction. Real d can be useful for a purely algebraic lemma, but it does not itself represent a torus dimension; that interpretation must remain separate.
- Representatives: PASS / not applicable; the predicate concerns real numbers, not quotient functions.
- Characterization: FAIL by the explicit γ=2 witness. No assertion about failure of the separate parameter-existence theorem inside its guarded range follows from this example.
- Arbitrary choice/junk: FAIL by totalized division. The existential witnesses themselves are legitimate and no `Classical.choose` is used.

Inside d>2,1<γ<2,α>0 and v<1, the missing explicit lower bounds on a,b,r,p,tilde-r,tilde-p,F,G are not by themselves a demonstrated defect: a/α>1; (38) implies b/α>d/2>1; p>d/2 and theta>1 imply r>1; (45),(46) give F,G>1; and (40),(41) express strictly positive reciprocals below one as convex combinations, giving tilde-p,tilde-r>1. All denominators there are genuine. This independent check addresses the warning in the note without mistaking an absent redundant field for an error. For d=3,γ=3/2,α=1, the valid witness (1,0,0,0,2,2,6,3,2,9,6,3,9) shows the intended finite system is nonvacuous. These equations describe numerical admissibility, not a PDE existence theorem or a replacement for the paper's main result. The known functional-analytic traps are inapplicable.

## Mechanical checks and scope

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` emitted no warning for this definition or any of its listed declarations, including no argument-free Prop warning. It exited 1 because the generated book, status edition and ledger are stale, not for these statements. Its task-status warnings are about other notes; nothing generated was rewritten. No existing comparison or seeded fixture was read. This audit did not compile a proof or record an approval. Constructors introduce exactly the listed fields; they are not existence theorems.
