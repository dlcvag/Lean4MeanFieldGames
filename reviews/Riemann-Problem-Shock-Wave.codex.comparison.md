# Fidelity comparison: Riemann-Problem-Shock-Wave

Auditor: codex (OpenAI). Date: 2026-12-05.

## Source premises and quantifiers (recorded before opening Lean)

Evans2010.pdf, printed pp. 153–154, §3.4.4, Theorem 4(i), formulas (53)–(55), visually checked. F is C² and uniformly convex; real states ul>ur are fixed. For every real x and t>0, set σ=(F(ul)-F(ur))/(ul-ur) and u=ul if x/t<σ, ur if x/t>σ. The value on the shock line is immaterial for the entropy solution's almost-everywhere class. Initial data have left/right states across x=0. The theorem says unique entropy solution. It does not assign a t=0 quotient or define nonconvex-flux entropy solutions by the same formula. Distinguish the algebraic profile from that theorem.

## Binder inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `F : ℝ → ℝ` | source | Real scalar flux. |
| `u_l : ℝ` | source | Left state. |
| `u_r : ℝ` | source | Right state. |
| `x : ℝ` | source | Spatial coordinate. |
| `t : ℝ` | source | Time coordinate; totalization outside positive times is explicitly disclosed. |

There are no hypotheses, bundles, project structures, derivatives or integrals in this definition. The entropy-solution hypotheses belong to a separate theorem, not hidden fields of F.

## Comparison and separate definition verdicts

The body at `lean/PDEBase/Spec/Hyperbolic/ConservationLaw.lean:90` is exactly `if x / t < (F u_l - F u_r) / (u_l - u_r) then u_l else u_r`. It agrees term for term with the note, including the right-state tie convention. The source formulas (54)–(55) agree off the shock line. Source convexity and ordering are necessary for its entropy-solution assertion, not to compute a total algebraic profile. The note separates those claims and links a separate solution theorem. There is no challenge or existential conclusion here.

Body: PASS. Carrier/type: PASS as the explicitly totalized real profile; this is not a subtype asserting every input is an entropy shock. Representative independence: PASS in the relevant sense: F and states are concrete data; the chosen profile agrees almost everywhere with the source's unspecified shock-line values for t>0. Changing F as a pointwise function at u_l or u_r can change the speed, so F must not be interpreted as an arbitrary almost-everywhere representative; it is not such a quotient in Lean or the source. Characterization: PASS for the source profile on its stated domain, not for an entropy solution at every arbitrary input. Arbitrary-choice dependence: PASS with explicit qualification that totalized divisions and the shock-line value are fixed conventions; no `Classical.choose` or unknown inverse is used.

## Endpoints, junk values, nonvacuity and traps

For t>0 and u_l>u_r both divisors are nonzero. At t=0 Lean sets x/t=0; the note states this in its Statement rather than quietly claiming the initial Riemann data. With F(s)=s²/2, u_l=1,u_r=0, t=0, the profile is indeed 1 for all x, including x>0. This is an explicitly disclosed extension, not an initial-data theorem. At u_l=u_r, both branches give that same state, despite the zero speed convention. Negative times are outside the entropy theorem. For reversed states the profile is generally non-entropic, again not claimed otherwise by the note's qualified explanation.

As a nondegenerate test, the same Burgers flux and states at t=1 give speed 1/2, value 1 for x<1/2 and 0 for x≥1/2. Rankine–Hugoniot holds exactly: σ(u_l−u_r)=F(u_l)−F(u_r). Uniform convexity gives F′(u_r)<σ<F′(u_l), the entropy ordering. Thus the intended domain is populated and the formula has the right orientation.

There are no witness-dependence issues and no weak theorem masquerading as the full existence/uniqueness result: this note is explicitly a definition. The finite scalar piecewise formula is readable. Compact support, L∞ duality, vector completeness and L¹ weak compactness traps do not occur.

Verdict: PASS — exact shock profile on the source domain, with the out-of-domain division conventions and shock-line representative explicitly disclosed.

## Mechanical warnings and audit scope

`python3 tools/mfg.py coherence` (without `--write`) reported stale built book/status editions, open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and 422 upstream declarations without notes. It printed no warning on this target and no argument-free Prop warning in its closure. The body was also inspected directly: it uses no project-defined argument-free proposition. The unrelated editions were not rebuilt. No other system's comparison or audit fixture was read; no audit record was written. This audit does not claim a new kernel replay.

