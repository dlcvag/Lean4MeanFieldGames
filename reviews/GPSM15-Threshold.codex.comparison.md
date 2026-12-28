# Fidelity comparison: GPSM15-Threshold

Auditor: codex (OpenAI). Date: 2026-12-05.

## Source premises and quantifiers (recorded before opening Lean)

literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex, technical lemma labelled techlemma, lines 515–537, and standing Hamiltonian exponents in lines 476–491. For dimension d>2 and the subquadratic exponent regime 1+1/(d+1)<γ<2, the lemma asserts existence of α_(γ,d) strictly greater than the displayed rational expression R(d,γ); for α below that existential threshold certain auxiliary parameters exist. The following remark says R(d,γ)>2/(d-2) for d>2 and 1<γ<2. A10 assumes 0<α<α_(γ,d). The rational expression is [-4(γ-4)²(γ-1)γ²+2d(-4+(γ-2)γ)(-4+(γ-4)(γ-2)γ)] / [(d-2)(γ-4)(γ-1)γ(-2(γ-4)γ+d(-4+(γ-2)γ))]. It is a lower bound for an existential threshold, not that threshold itself. Outside this regime its denominator can vanish.

## Binder inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `d : ℝ` | typing | Real argument of the named rational expression; source dimensions embed here from integers. |
| `γ : ℝ` | source | Real growth exponent. |

There are no hypotheses or structures. In particular, this definition does not take an `Admissible` witness or a structure containing the parameter lemma. The neighboring `Admissible` declaration is not in its body and contributes no hidden fields.

## Source against note and note against Lean

The numerator and denominator in `examples/GomesPimentelSanchezMorgado2015/lean/Papers/GomesPimentelSanchezMorgado2015/Spec/Definitions.lean:25` reproduce every factor and parenthesis of the source TeX line 519. The note also reproduces that expression. The argument order in Lean is (d,γ); the note's notation T(γ,d) is a written convention with both variables explicitly named, not an application reversing the Lean inputs. The name “threshold” is project terminology. Fidelity explicitly states that the source's α_(γ,d) is strictly greater than this expression and is not defined to equal it. No existence of auxiliary parameters is being inferred from merely defining the expression. There is no challenge for this definition.

The real carrier for d is an algebraic extension of a formula, not a theorem asserting a noninteger-dimensional PDE. The Statement says the expression is totalized at poles, so it does not assert ordinary division there. I do not treat the type choice as a source theorem generalized without proof.

## Separate definition verdicts and algebraic check

Body: PASS, term-by-term equality with the printed lower bound. Carrier/type: PASS for a total real rational-expression function, with the source's integer-dimensional regime explicitly distinguished. Representative independence: PASS; scalar real arguments, no equivalence classes. Characterization: PASS as the explicit lower bound; not the unnamed existential α_(γ,d), and the note says so. Arbitrary choice: PASS with an explicit fixed convention at poles. There is no `Classical.choose` witness for α_(γ,d); division at zero is deterministic and disclosed.

For an independent check of the behavior paragraph, put s=4+2γ−γ² and B=ds−2γ(4−γ). For d>2 and 1<γ<2, s>0 and

    B = (d−2)s + 4(2−γ) > 0.

The original denominator is (d−2)(4−γ)(γ−1)γ B, a product of positive factors. Polynomial expansion of the numerator minus 2/(d−2) times this denominator leaves 2d(2−γ)²s. Dividing gives exactly the note's positive-correction identity, valid for all real d>2 in this algebraic calculation. This supplies an independent proof sketch rather than relying on the named implementation lemma. In particular T>2/(d−2) on that regime. At d=3,γ=3/2, the numerator is 519/16 and denominator 405/32, so T=346/135>2. At d=2,γ=3/2, the numerator is 49/4 and denominator zero, agreeing with the note's disclosed Lean value 0.

## Vacuity, junk values and scope

This is a function definition without a premise to make vacuous. The above interior example is a genuine ordinary rational value. Poles at d=2 or γ=0,1,4, or at B=0 are outside the quoted nonvanishing regime; the Statement expressly covers them by the zero-division convention. There are no integrals or derivatives whose default values can conceal a false analytic statement. Endpoints are included in the total definition, but no positivity or parameter-existence theorem is claimed at them. The finite scalar expression is cumbersome because the source expression is cumbersome, not because of an unnecessary abstract setting. The useful alternative factorization improves readability and has been checked.

This is not the technical parameter lemma disguised as a weak result: that lemma and the strict-lower-bound remark are separate named results. There are no theorem witnesses whose dependence could be wrong. No compact-support, L∞ duality, vector target or L¹ compactness trap occurs.

Verdict: PASS — exact printed rational lower bound, correctly distinguished from the existential threshold and explicitly totalized at poles.

## Mechanical warnings and audit scope

`python3 tools/mfg.py coherence` (without `--write`) reported stale built book/status editions, open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and 422 upstream declarations without notes. It printed no warning on this target and no argument-free Prop warning in its closure. The body was also inspected directly: it uses no project-defined argument-free proposition. The unrelated editions were not rebuilt. No other system's comparison or audit fixture was read; no audit record was written. This audit does not claim a new kernel replay.

