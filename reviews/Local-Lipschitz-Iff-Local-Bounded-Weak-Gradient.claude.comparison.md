# Fidelity audit (claude): Local-Lipschitz-Iff-Local-Bounded-Weak-Gradient

## Premises from the source
Evans and Gariepy 2015, Theorem 4.5 (section 4.2.3): U open in R^n (standing assumption of Chapter 4), f : U -> R. Then f is locally Lipschitz continuous in U if and only if f is in W^{1,infinity}_loc(U). W^{1,p}_loc(U) means f in L^p_loc(U) with weak first partials g_i in L^p_loc(U), i.e. the integral of f times d_i phi equals minus the integral of g_i phi for all phi in C_c^infinity(U) (the source takes test functions with compact support in U). As is usual for Sobolev functions, f is an a.e.-class, so locally Lipschitz means: has a locally Lipschitz representative. Evans 2010, section 5.8.2 gives the same remark.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n : N | source | dimension |
| U open (hU : IsOpen U) | source | U open subset of R^n, standing assumption |
| u : R^n -> R (defined off U too) | typing | the source's f is defined on U only; Lean needs a total function, only values a.e. on U matter (both sides use u only on U: integrals against test functions supported in U, and a.e. equality on U) |
| v locally Lipschitz on U, u = v a.e. on U | source | locally Lipschitz representative, the a.e. reading of the source |
| u locally integrable on U | source | membership in L^1_loc(U) is part of W^{1,infinity}_loc(U) (the source needs L^infinity_loc, which is implied here by the Lipschitz conclusion, so this is not stronger) |
| g locally integrable on U | source | weak gradient in L^1_loc, part of the definition of weak derivative |
| for each compact K in U, exists L with norm g <= L a.e. on K | source | g in L^infinity_loc(U; R^n), spelled out; L depends on K only, as the source |
| test functions phi : C^1, compact support, tsupport phi in U | standing | weak derivative convention. The source uses C_c^infinity(U); C^1 with tsupport in U is equivalent for locally integrable u and g by mollifying phi (phi_eps -> phi in C^1 uniformly with supports in a fixed compact subset of U), so the equivalence statement is unchanged. tsupport (not HasCompactSupport on restricted measure) is used, so the known trap is avoided |
| index i : Fin n, identity with integral over whole R^n | source | integrals over R^n of functions vanishing outside the compact tsupport phi in U; integrable there because u, g are locally integrable on U |

## Note against source
Same theorem, with the correct a.e. reading and an explicit definition of the weak gradient. Nothing restricted. The equivalence uses L^1_loc for u, which is weaker than the source's L^infinity_loc but the theorem remains true (the result gives u locally Lipschitz hence locally bounded), so the statement is not weakened in content. The existential g is the weak gradient, unique a.e., so there is no hidden freedom.

## Note against Lean
Lean statement matches the note: (exists v, LocallyLipschitzOn U v and u =ae[volume.restrict U] v) iff LocallyIntegrableOn u U and exists g with local integrability, the compact-set bound (L : NNReal depending on K) and the integration-by-parts identity for every C^1 compactly supported phi with tsupport phi in U and every index i. Junk values: fderiv of phi is genuine since phi is C^1; integrals are over integrable functions as argued above (u*d_i phi is locally integrable on U times a compactly supported bounded function in U, similarly g_i*phi), so the junk value 0 of the integral never arises. The norm on EuclideanSpace is the Euclidean norm, as in the note. n = 0 is harmless (everything trivial).

## Vacuity
Hypotheses satisfiable (u = 0, g = 0). Not vacuous: the forward direction really produces g from v. The statement is true for every open U, including empty and disconnected, by the standard argument (local mollification and McShane extension).

## Weak target
It is the whole Theorem 4.5 (both directions), not a fragment.

Verdict: PASS
