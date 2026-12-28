# Fidelity audit (claude): Riemann-Problem-Initial-Data

## Premises from the source
Evans 2010, section 3.4.4, equation (53), p. 153: Riemann's problem for u_t + F(u)_x = 0 with u = g on t = 0 where g(x) = u_l for x < 0 and u_r for x > 0, u_l and u_r constants. The value at x = 0 is not specified (a null set; integral solutions do not see it).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| u_l u_r : R | source | the two constant states |
| x : R | source | the variable of g |
| the value at x = 0 set to u_r (case x < 0 gives u_l, else u_r) | typing | Lean needs a total function; the source leaves x = 0 unspecified and only a.e. values matter |

## Note against Lean
riemannInit u_l u_r x := if x < 0 then u_l else u_r. Equals the source on x not equal to 0. The value g(0) = u_r is a choice, stated in the note and docstring, and affects nothing: integral solutions only use g through integrals over R (Lebesgue measure zero for {0}), and the Riemann shock and rarefaction theorems use the formula only a.e.

## Definition verdicts
Body: correct. Type: R -> R. Well-defined independently of representatives: g itself is the representative; the only non-source choice is the null-set value, stated openly. Characterizes the source's datum a.e.; no other arbitrary choice or junk value (no division, derivative or integral).

Verdict: PASS
