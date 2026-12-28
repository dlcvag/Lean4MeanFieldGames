# GU-Distributional-HJ — fidelity audit

## Premises from the source

I checked literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex against
the PDF in that arXiv directory. Problem 1 uses any spatial dimension d in ℕ,
Q = (0,T) × 𝕋ᵈ, finite T > 0, Lebesgue measure and periodic space. H is Lebesgue
measurable, with H and its p-gradient jointly continuous in Euclidean p and r ≥ 0
at almost every space-time point.

Definition 1.1(2), (1.3), and §2.1 use a nonnegative L¹ density m and a BV value
u with absolutely continuous spatial derivative Du in L¹. Write duₜ = a dz + σ with
a in L¹ and σ singular. For h = H(z,Du,m) acting as a function distribution, test
−duₜ + h dz ≤ 0 against every nonnegative smooth test compactly supported inside Q.
The paper identifies this with a ≥ h a.e. and σ ≥ 0. Equality a = h a.e. on m > 0
is a separate requirement.

## Binders and fields

| Binder or hypothesis | Classification |
| --- | --- |
| d, natural spatial dimension | standing |
| T, finite horizon | standing |
| z, a.e. space-time point in Q | standing |
| H, Hamiltonian | source |
| Ambient functions extend the coordinates beyond Q and r beyond the physical domain | typing |
| m, density field | source |
| Du, spatial gradient | source |
| ν, finite signed time derivative | source |
| External BV value u interpreting ν | source |
| External initial trace u0 | source |
| External terminal trace uEnd | source |
| External IsBVCylinder.function_integrable | source |
| External IsBVCylinder.gradient_integrable for each index i | source |
| External IsBVCylinder.weak_gradient | source |
| External IsBVCylinder.timeDeriv_carried | source |
| External IsBVCylinder.initialTrace_integrable | source |
| External IsBVCylinder.terminalTrace_integrable | source |
| External IsBVCylinder.green | source |
| φ, arbitrary test | source |
| TestFunction.toFun | source |
| TestFunction.contDiff, C¹ | source |
| TestFunction.periodic, spatially | source |
| k, arbitrary integer translation | standing |
| t, time | standing |
| x, spatial coordinate | standing |
| HJDistributional.integrable, global L¹ of the composite | ruled (plan.md section 7, stated restriction to integrable H) |
| HJDistributional.le, integral inequality | source |
| φ ≥ 0 everywhere | source |
| a, lower support cutoff | source |
| b, upper support cutoff | source |
| a > 0 | source |
| b < T | source |
| φ(t,x) ≠ 0 implies a ≤ t ≤ b | source |

Verdict: PASS

**Body — pass.** The note spells out the global integrability requirement and the
test inequality in `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Supplementary.lean:36–41`.
The two fields of `HJDistributional.mk` match them, including the direction of
the inequality. Equation (1.3) at source lines 252–262 puts the time derivative
on the right after rearranging. This predicate addresses just its first line.
There is no independent challenge target.

**Carrier — pass.** H, m and Du enter only through the scalar composite. The
predicate accepts a signed measure as an argument. Being the derivative of u
carried by Q is supplied by the surrounding BV datum, as the note indicates.
In isolation the test cannot check that support condition. A boundary atom is
invisible. If T ≤ 0 the cylinder is empty and the predicate is trivial, outside
Problem 1.

**Representatives — pass.** The left side depends only on the a.e. class of the
composite. The right side needs actual continuous tests, since ν may charge
volume-null sets. Lifting a torus test periodically defines its values even on
the faces. No evaluation of a volume-a.e. test representative against ν is used.

**Characterization — pass on the stated domain.** The Statement requires L¹(Q)
and Fidelity distinguishes the local condition. This is a genuine restriction
under section 7. For example, take d = T = 1, all solution and boundary data zero
and H = −1/t on Q, independent of p and r. The inequality holds distributionally
against every interior test and the other solution conditions hold, but this H
is not globally integrable. Thus the definition cannot replace the unrestricted
first line of (1.3) without qualification. Under Assumption 2 an MFG solution has
h = a on positive density and −CV ≤ h ≤ a on vacuum, restoring global integrability.

The support witness controls actual nonzero points. Its closed strip lies strictly
inside the time interval and contains the closure of that set on the torus. Conversely
a compactly supported test has such cutoffs. The zero test does too for T > 0.
Periodic extension and zero extension in time preserve nonnegativity. Convolution
with a positive smooth approximate identity gives uniform approximation with support
inside a slightly larger interior strip. This proves that C¹ and smooth tests give
the same order here. Compact support relative to a restricted volume alone would
not suffice.

The test is bounded, by periodicity and compactness of the strip modulo the lattice.
Thus the L¹ product and both integrals against the finite Jordan parts converge.
There is no derivative fallback, division, infinite-dimensional duality or L¹
compactness step.

**Choice — pass.** Jordan integration is canonical. There is no selected extension
of H or arbitrary test. With zero data the predicate holds, whereas changing H
to 1 on a positive cylinder violates it on a nonzero nonnegative interior bump.
This is a nontrivial characterization on the declared integrable class.

## Mechanical checks

`mfg.py coherence` emitted no statement-specific warning. No argument-free local Prop
appears as a hidden assumption. Coherence reports a mismatch for this note’s generated
book entry and a stale ledger. I assessed the Statement and the current export.
