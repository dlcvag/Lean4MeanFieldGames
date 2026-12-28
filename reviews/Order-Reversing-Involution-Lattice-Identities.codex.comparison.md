# Fidelity comparison: Order-Reversing-Involution-Lattice-Identities

## Source premises reconstructed before reading Lean

Source read first: literature/books/Tran2021/appendix-L-characterization.tex. Appendix C fixes real Euclidean space and the class of lower semicontinuous convex extended-real functions, including the two constant infinities, asserting that only the constant bottom can attain minus infinity. Throughout, T maps this class to itself, reverses pointwise order, and T(T(phi)) = phi for every member. The envelope in C.2 is the greatest member below the pointwise infimum. These are standing hypotheses, not conclusions to assume separately. The printed description of the class needs checking against its asserted exclusion of partial minus-infinity functions.

Lemma C.2, lines 61–86: for every indexed family f_alpha in the class, T(envelope(inf_alpha f_alpha))=sup_alpha T(f_alpha), and envelope(inf_alpha T(f_alpha))=T(sup_alpha f_alpha). No nonemptiness or finiteness of the index set is stated. Equalities are of functions, hence at every x; T swaps constant top and bottom for the empty-family case.

## Binder and hypothesis inventory

The following rows apply to both identities; the second has exactly the same inputs.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing — dimension of the real Euclidean space |
| `T : (ℝⁿ → EReal) → (ℝⁿ → EReal)` | typing — total extension of the source map; only class inputs are constrained |
| `hT : IsOrderReversingInvolution T` | source — the standing assumptions of Theorem C.1 |
| `hT.1`: for every `φ ∈ CvxClass n`, `T φ ∈ CvxClass n` | source — the source declares a self-map of the class |
| `hT.2.1`: for every `φ ∈ CvxClass n`, `T (T φ) = φ` | source — involution on the class |
| `hT.2.2`: for every `φ`, every `ψ`, their class memberships and `φ ≤ ψ` imply `T ψ ≤ T φ` | source — reversal of pointwise order |
| Binder `φ` inside the closure, involution and order-reversal conjuncts | source — every member of the source class |
| Premise `φ ∈ CvxClass n` inside those conjuncts | source — restricts the assertions to the declared domain |
| Binder `ψ` inside order reversal | source — every second class member |
| Premise `ψ ∈ CvxClass n` inside order reversal | source — the second function belongs to the domain |
| Premise `φ ≤ ψ` inside order reversal | source — the pair to which reversal applies |
| `CvxClass`: convexity of each class member (`ERealConvex`) | standing — convex functions; no hidden smoothness |
| `CvxClass`: lower semicontinuity of each class member | standing — Appendix C opening convention |
| `CvxClass`: each member either avoids bottom everywhere or is constant bottom | ruled (plan.md section 7, Restricted statements and project lemmas) — explicitly disclosed corrected class; misprint 34 in paper_registry/misprints/Tran2021.md and finding TRAN-APP-C-CVX-CLASS |
| `ERealConvex` binder `u` | standing — every first endpoint of a convex combination |
| `ERealConvex` binder `v` | standing — every second endpoint of a convex combination |
| `ERealConvex` binder `t : ℝ` | standing — every convex-combination weight |
| `ERealConvex` premise `0 ≤ t` | standing — includes the zero endpoint |
| `ERealConvex` premise `t ≤ 1` | standing — includes the unit endpoint |
| `ERealConvex` premise excluding `F u = top` and `F v = bottom` | standing — undefined mixed-infinity sum; automatic for the corrected class |
| `ERealConvex` premise excluding `F u = bottom` and `F v = top` | standing — the other ordering; automatic for the corrected class |
| `ι : Type*` and its universe level | typing — arbitrary indexing set, with no nonemptiness assumption |
| `f : ι → ℝⁿ → EReal` | source — the indexed family |
| `hf : ∀ α, f α ∈ CvxClass n` | source — every family member is in the class |
| `α : ι` in `hf` and in both pointwise suprema | source — every index, including an empty index set |
| `x : ℝⁿ` in the function equalities | source — equality at every point |
| Envelope subtype witness `g : ℝⁿ → EReal` | standing — every candidate minorant in the class |
| Envelope subtype field `g ∈ CvxClass n` | standing — envelope is taken within the source class |
| Envelope subtype field `∀ α, g ≤ f α` (or `g ≤ T (f α)`) | source — common pointwise minorant |

## Source → note → Lean

`lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/Basic.lean:318` and line 342
match `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean:30` and line 40.
They are exactly the note's two function equalities, not one inequality or a finite-family
substitute. All indices and all spatial points are covered. No witnesses or constants are
chosen in the conclusions.

The source calls the operation a convex envelope; its application of T requires an envelope
in its lower semicontinuous class. The note explicitly adopts that closed envelope. The body
at `lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:53` is the pointwise supremum
of all class minorants. Constant bottom is one minorant, and a supremum of class members is
again in the class, so this body characterizes the greatest such minorant. For the empty
family it is top, while the pointwise supremum is bottom. No boundedness prerequisite of a
real-valued supremum has been silently dropped: these suprema are in the complete lattice
`EReal`.

Independent argument: let e be the envelope and s=sup T(fα). Order reversal gives T(e)≥s.
Put g=T(s); closure and involutivity imply T(g)=s. Since s≥T(fα), g≤fα for each α, so g≤e
and T(g)≥T(e). Thus equality holds. Apply this result to the family T(fα) and then apply T
for the second equality. For an empty family the same argument says T(top)=bottom and
T(bottom)=top. The statements remain valid for n=0. This verifies the actual full targets.

## Definitions, source correspondence and independent checks

The citation key `tranHamiltonJacobiEquationsTheory2021` resolves in
`bibliography/mfgv10_nn.bib` to Tran's 2021 AMS book. The indicated TeX passage was read directly.
The local definition closure was inspected, rather than trusting the names of its predicates.
`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:41` defines the class, and line 47
defines the three conjuncts of `IsOrderReversingInvolution`. In particular, it does not assume
the representation theorem, preservation of delta functions, or affinity of parameter maps.
An arbitrary map on the class extends to all functions (for example by setting its value off
the class to zero); the closure conjunct keeps every subsequent application inside the class.
Thus this total-function carrier does not impose an extra mathematical condition.

The source's printed class description is defective, as already recorded in misprint 34 and
`paper_registry/Tran2021.toml` finding `TRAN-APP-C-CVX-CLASS`. For n≥1 the function equal to
−∞ at 0 and +∞ elsewhere has a closed convex epigraph but is not constant bottom; its
biconjugate is constant bottom. The note explicitly uses the corrected class, not the literal
larger class. This audit accepts the disclosed restriction under section 7, and does not claim
that the uncorrected printed assertion has been proved. On the corrected class the convexity
inequality agrees with ordinary epigraph convexity: for nonnegative weights only finite/top
values are mixed, while the constant-bottom case is separate. Weights 0 and 1 produce the
usual endpoint inequalities. There is no hypothesis about differentiability or integrability.

Definition checks for this theorem's closure: **body — PASS** for the explicit class and
order-reversing involution just described; **carrier — PASS**, real Euclidean space and the
full extended reals, including constant top and bottom; **representative independence — PASS**,
these are pointwise functions, not equivalence classes; **characterization — PASS for the
explicitly corrected class**, not for the defective literal source class; **arbitrary choice —
PASS**, no choice-defined parameter map or zero fallback occurs in the statement. The
`noncomputable` markers on suprema and coordinate equivalences do not specify arbitrary values.

The Legendre transform is a genuine witness to `hT`: the finite-dimensional Fenchel–Moreau
theorem gives involutivity on proper closed convex functions; constant top and bottom are
exchanged directly. It reverses order by reversing each term in the defining supremum.
Thus the assumptions are satisfiable and do not smuggle in the desired classification.
Neither the compact-support trap, the L-infinity duality trap nor weak compactness in L1 is
involved. The real finite-dimensional target is explicit.

## Mechanical warnings and scope of verification

The existing production/challenge exports were read without rebuilding. Applying the same
`coherence.disguised_theorems` check used by `mfg.py coherence` to this note produced no
argument-free-Prop warning. Its listed local definition closure was also checked against the
source files. Generated proof constants in that closure are typing witnesses, not additional
premises. No full coherence run, build, audit-recording command or commit was performed.
No other system's comparison was read. `mfg.py audit-form` is the final form check.

Verdict: PASS — both full lattice identities match Lemma C.2 on the explicitly corrected class, with the closed-envelope convention disclosed and empty families handled.
