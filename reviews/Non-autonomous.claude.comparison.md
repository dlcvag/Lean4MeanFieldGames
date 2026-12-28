# Fidelity audit (claude, claude-audit-2): Non-autonomous

## Premises (from the source, before the Lean)

Gomes, Pimentel and Voskanyan 2016 (GPV), Section 4.4 (text read). Proposition 4.12 (p. 41) gives d/dt of the integral of m^beta bounded by C times the squared norm of b in L^p times the L^q norm of m^beta minus a dissipation term; for p = infinity, q = 1 this reads y' at most C ||b||^2_infinity y. The book closes such differential inequalities by Gronwall's inequality (invoked by name in GPV in two later arguments); it never states the abstract Gronwall lemmas with a time-dependent weight, and the sublinear variant with y^a, 0 less than or equal to a at most 1, is not printed either. So the note does not restate a printed lemma: it states the abstract ODE steps that the section's proofs use. Both bounds are standard mathematics; I prove them below. The note's Fidelity says it "formalizes the differential Gronwall step closing" Proposition 4.12, which is an accurate description of an extracted step, not a claim that the book prints these statements.

## Proof sketch (own)

Part 1: W(t) = integral of w from 0 to t is C^1 on [0,T] (w continuous), W at least 0. g(t) = e^{-W(t)} y(t) has derivative within [0,T] equal to e^{-W}(y' - w y), at most D e^{-W}, at most D. So g(t) - D t has nonpositive derivative within [0,T], hence is nonincreasing, giving g(t) at most g(0) + D t = y(0) + D t, i.e. y(t) at most (y(0)+Dt) e^{W(t)}. Part 2: for y at least 0 and 0 at most a at most 1, y^a is at most y + 1 (if y at most 1 then y^a at most 1, including 0^0 = 1; else y^a at most y). So y' at most C y + (C + D), and Part 1 with w constant C and drift C + D gives y(t) at most (y(0) + (C+D) t) e^{C t}. Both are true as stated, with no constant depending on y.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| T real, 0 at most T | typing | The time horizon; the interval [0,T] is empty otherwise |
| D real, 0 at most D (and C at least 0 in part 2) | source | Nonnegative drift/forcing constants as in the book's estimates |
| w continuous on [0,T], w nonnegative | standing | Standard hypotheses of the differential Gronwall lemma (w stands for the squared L^infinity norm of b, nonnegative); continuity makes the primitive differentiable everywhere on [0,T] |
| y and its derivative function y' with HasDerivWithinAt on [0,T] at every point of [0,T] | source | The differential inequality is posed for the integral of m^beta, a differentiable function of time on [0,T]; one-sided derivatives at the endpoints, no bare deriv junk |
| y'(t) at most w(t) y(t) + D | source | The differential inequality (Prop. 4.12 with p = infinity, q = 1) |
| a with 0 at most a at most 1, y nonnegative on [0,T], y'(t) at most C y(t)^a + D | source | Sublinear differential inequality; nonnegativity of y makes the real power y^a meaningful (no negative-base junk) |

## Theorem verdicts

Conclusions as in the note; constants: none beyond the data (the bound is explicit). No junk: derivatives are given by HasDerivWithinAt, the integral of w is the integral of a continuous function, rpow bases are nonnegative. Vacuity: hypotheses are satisfied, for example by y constant 0 and D = 0. The Lean statements agree with the challenge file Challenges.AnalysisBase.TimeSpaces.DifferentialInequalities. No argument-free Prop, no definitions.

Verdict: PASS
