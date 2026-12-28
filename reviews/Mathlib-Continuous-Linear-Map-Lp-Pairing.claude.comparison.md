# Audit of Mathlib-Continuous-Linear-Map-Lp-Pairing (system claude)

## Premises (from the source, which is Mathlib's docstring and definition)

Docstring: the natural pairing between `Lp E p mu` and `Lp F q mu` for Hölder conjugate p, q, valued in G, induced by `B : E ->L[K] F ->L[K] G`, given by `∫ x, B (f x) (g x) ∂mu`. Definition: `(L1.integralCLM' K).postcomp (Lp F q mu) ∘L (B.holderL mu p q 1)`. Instances: NontriviallyNormedField K, normed groups and K-spaces E, F, G, `Fact (1 ≤ p)`, `Fact (1 ≤ q)`, `p.HolderConjugate q`, `NormedSpace ℝ G`, `SMulCommClass ℝ K G`, `CompleteSpace G`.

## Definition verdicts

- Body: matches; the note describes the composition of the Hölder multiplication into L^1 with the Bochner integral and the formula `∫ B(f x)(g x)`, which is Mathlib's `lpPairing_eq_integral`.
- Carrier/type: `Lp E p mu ->L[K] Lp F q mu ->L[K] G`; the note says so.
- Representatives: defined on Lp classes (the integral formula is independent of representatives, being a.e. equal integrands).
- Characterizes what the source means: yes. The norm bound with ‖B‖ in the behaviour section is the Hölder inequality and holds, including at (1, infinity) and (infinity, 1).
- Arbitrary choice/junk values: the integral is a Bochner integral, but on Lp elements the integrand is integrable by Hölder, so the junk value 0 does not occur. G complete is needed for this and is stated.
- Links resolve.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| alpha, measurable space, mu | source |
| K nontrivially normed field | typing |
| E, F normed K-spaces | source |
| G complete normed, normed over R, SMulCommClass R K G | typing |
| p, q with Fact (1 ≤ p), Fact (1 ≤ q), HolderConjugate p q | source |
| B continuous K-bilinear map | source |

## Mechanical warnings

None: all arguments are explicit; no argument-free Prop.

Verdict: PASS
