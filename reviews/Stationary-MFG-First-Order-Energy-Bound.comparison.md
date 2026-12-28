# Fidelity comparison: Stationary-MFG-First-Order-Energy-Bound

Auditor: codex. Date: 2026-11-29.

## Source premises recorded before opening Lean or challenge

Local GPV Chapter 6 standing assumptions, printed p.61: normalized torus, epsilon≥0, V smooth, and classical u,m smooth with m strictly positive and integral one; Hbar is a real constant. Equation (6.1) is -epsilon Delta u+|Du|²/2+V=F(m)+Hbar and -epsilon Delta m-div(m Du)=0. The coupling may be local or nonlocal. Where needed, (6.4) requires integral F(m)≤C+one-half integral m F(m), with a constant fixed by the data, not by the chosen solution. Every admissible classical solution is quantified after fixing the data and constants. Proposition 6.1 (p.62, §6.1) assumes F≥0 and concludes Hbar≤sup V. Proposition 6.3 (p.62, §6.2) uses (6.4) and concludes a uniform bound on integral [|Du|²(1+m)/2 + mF(m)/2]. Corollary 6.4 (§6.2, pp.62–63) also uses F≥0 and yields |Hbar|≤C independent of the solution. The latter two results are in §6.2, not §6.1.

The citation locators above were collected from note metadata/fidelity lines only; the substantive note and Lean comparison follows after this source-first record. No substantive text or reasoning from another comparison was consulted. A later filename-selection command checked author/date prefixes of review files and printed note contents only; it did not display other comparison arguments.

## Binder and hypothesis table

Each row classifies a binder or hypothesis; the explanation includes its nested quantifiers. Fields of project bundles are expanded below. `ruled` classifications use the concrete-setting generalization policy in plan.md section 14 and the independent proof sketch in this comparison; they do not claim a new owner decision.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| d : ℕ | ruled | plan.md section 14: Includes the singleton d=0; proof below covers empty derivative sums. |
| ε : ℝ | ruled | plan.md section 14: Source ε≥0; only energy allows arbitrary sign because diffusion cancels. |
| Hbar : ℝ | source | Candidate ergodic constant. |
| CF : ℝ | source | Specified constant in (6.4). |
| MV : ℝ | source | Specified bound on the fixed potential. |
| V : SmoothPeriodic d | standing | Smooth periodic potential/value/density. |
| V.toFun | typing | Function on Euclidean space. |
| V.smooth | standing | Global C-infinity regularity, exactly the chapter standing classical convention. |
| V.periodic | standing | For every integer k and point x, f(x+k)=f(x). |
| u : SmoothPeriodic d | standing | Smooth periodic potential/value/density. |
| u.toFun | typing | Function on Euclidean space. |
| u.smooth | standing | Global C-infinity regularity, exactly the chapter standing classical convention. |
| u.periodic | standing | For every integer k and point x, f(x+k)=f(x). |
| m : SmoothPeriodic d | standing | Smooth periodic potential/value/density. |
| m.toFun | typing | Function on Euclidean space. |
| m.smooth | standing | Global C-infinity regularity, exactly the chapter standing classical convention. |
| m.periodic | standing | For every integer k and point x, f(x+k)=f(x). |
| F : ℝ → ℝ | excess | Restricts source local-or-nonlocal coupling to a spatially homogeneous scalar local map; missing restricted-case disclosure. |
| hF_cont | ruled | plan.md section 14: Continuity on (0,infinity) weakens source smoothness; composition suffices. |
| hm_pos | standing | For every x, m(x)>0. |
| hm_mass | standing | Cell integral m=1. |
| hHJ | source | For every x, source HJB with explicit coordinate sums. |
| hFP | source | For every x, source classical FP divergence equation. |
| hV_bdd | source | For every x, absolute V(x)≤MV; potential-data bound. |
| hF_cond | source | Integral F(m)≤CF+one-half integral mF(m); source (6.4). |
| partialDeriv: d | typing | Inherited dimension. |
| partialDeriv: i | typing | Each of the finitely many coordinates. |
| partialDeriv: f | typing | u, m, a first derivative, or smooth product m∂u. |
| partialDeriv: x | typing | Every evaluation point. |
| euclideanCell: d | standing | Unit-volume periodic cell. |
| euclideanCell: x | standing | Candidate point in the unit cell. |
| euclideanCell: i | standing | Every coordinate obeys 0<x_i≤1. |

## Source → note → Lean → challenge

The actual theorem and challenge signatures match after whitespace normalization. The note accurately prints the coordinate derivatives, signs, cell, inequalities and constants. SmoothPeriodic has precisely the three fields expanded above; no hypothesis is smuggled into the bundle. The source's classical convention is C-infinity, so the bundled smoothness is not an excess restriction.

However GPV's standing assumptions on p.61 explicitly include both scalar local F and nonlocal operators F:P(T^d)→C-infinity(T^d). This note only handles F:ℝ→ℝ. The Statement shows that type, but Fidelity says “This is” the proposition/corollary and does not tell the reader that the source also covers nonlocal couplings and this statement proves less. That fails the precise restricted-case conditions in plan.md §7. It is a source-coverage failure, not a false bound. The section locator also needs correction: Proposition 6.3 and Corollary 6.4 are in §6.2, not §6.1, as the rendered p.62 confirms. 

Concrete counterexample to coverage: on the one-dimensional unit torus set a(x)=2+sin(2πx) and define ℱ[ρ](x)=a(x)+1+∫sin(2πy)dρ(y) for every probability measure ρ. This is a genuinely nonlocal smooth output between 1 and 5, so source condition (6.4) holds uniformly with CF=5 (the first integral is at most 5 and the weighted integral is nonnegative). Choose u=0, m=1, V(x)=a(x)+1, Hbar=0. The source system holds for every ε≥0, with positive smooth density and unit mass. No scalar function f can give f(m(x))=ℱ[m](x), because f(1) is constant whereas ℱ[1](x)=3+sin(2πx). The source branch omitted by the note therefore contains concrete admissible data and solutions.

## Independent proof and constant dependence

Write A=∫|Du|²(1+m)/2, B=∫mF(m), C=∫F(m), D=∫V(m-1). Cross-testing HJB and FP and periodic integration by parts gives A+B=D+C. The Laplacian terms cancel for every real ε. By (6.4), C≤CF+B/2; also D≤MV∫(m+1)=2MV. Hence A+B/2≤CF+2MV, exactly the target. The constant depends on the specified CF and MV alone and not on ε,u,m,Hbar. A uniform estimate over a solution family requires the same CF to satisfy (6.4) for that family; the theorem does not manufacture such a coupling constant.

The explanatory claim of separate L² and coupling bounds needs a lower bound on B (or F≥0); the displayed theorem itself only bounds their sum. For instance u=0,m=1,V=0,F=-K,Hbar=K satisfies the hypotheses with CF=0,MV=0 for every K≥0 and gives B=-K. Therefore the one-sided sum estimate alone does not give an absolute bound on the coupling energy. This does not refute the displayed inequality.

## Nonvacuity, definitions, and junk values

Constant u=0,m=1,V=F=0,Hbar=0 satisfies the hypotheses (with CF=MV=0 when present). This works at d=0 too: the cell is a singleton of volume one and all coordinate sums vanish. All differentiated functions, including m∂u, are globally smooth, so fderiv is genuine. For energy/absolute bounds, positivity of smooth m on the compact cell gives a positive minimum; continuity of F on positive inputs therefore makes F(m) and mF(m) continuous and integrable. For the upper bound there is no integral. Smooth periodic V has nonempty bounded range, so `sSup` is an ordinary supremum rather than a default value. Data at nonpositive arguments of the totalized F never enter. None of these definitions uses an arbitrary choice. The notation is standard coordinate PDE notation.


## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`: 989 notes, 0 problems. No warning named this statement; in particular no argument-free Prop warning was printed for it. The global notice about 388 upstream declarations lacking notes is not a warning that this theorem assumes any of those declarations as an unproved proposition. The relevant project definitions were also inspected directly. No build, audit/approval recording, or Git write was performed. The conclusion here concerns fidelity, not a fresh kernel replay. No expected seeded-test verdicts were read.

The compact-support/restricted-measure trap, L-infinity duality trap, weak compactness in L1, and infinite-dimensional vector-target trap do not occur: the statements use concrete finite-dimensional real spaces, finite sums, classical derivatives, and/or cell integrals. Where applicable, the separate integrability and derivative checks above address the totalization traps.

Verdict: FAIL — The mathematical estimate and challenge agree, but the omitted nonlocal source case is not disclosed as required by plan.md §7.
