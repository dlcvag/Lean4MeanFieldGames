# Fidelity comparison: Power-Growth-Coercivity-Bounds

Auditor: codex. Date: 2026-12-15. No other auditor's comparison was read.

## Source reconstruction, recorded before opening the note or Lean

The checked source is `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`,
the local revised manuscript named by `paper_registry/FerreiraGomesUcer2025.toml`.
The bibliography key `ferreiraSolvingMeanFieldGames2025` names Ferreira, Gomes and
Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces*;
the bibliography now dates the published article 2026. This comparison checks
the cited revised manuscript, not an unexamined published version.
Its SHA-256 is
`681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`,
which matches the registry's `source_sha256`.

Source premises and quantifier order:

1. The setting is the finite-dimensional periodic torus, with spatial variable
   `x`, momentum `p` in Euclidean space, and density `m>0` (notation at source
   lines 365–367). The source distinguishes strictly positive and nonnegative
   densities. The Hamiltonian is real valued on positive densities.
2. Assumption `onH.powergrowth` (lines 457–466) first fixes a Hamiltonian with
   the measurable/Carathéodory regularity of `a:regularityH`: joint measurability
   and continuity of `H(x,·,·)` and its actual momentum gradient for almost every
   spatial point. It asserts the existence of constants `C>0`, `α>1`, `β>0`,
   chosen before `x,p,m`, such that for almost every `x` and every `p,m>0`:
   `H(x,0,m) ≤ -m^β/C+C`,
   `|D_p H(x,p,m)| ≤ C(|p|^(α-1)+m^(β-β/α)+1)`, and
   `H(x,p,m) ≥ |p|^α/C-C(m^β+1)`.
3. The manuscript's standing monotonicity assumption `onH.monotone`
   (lines 418–429) holds for almost every `x` and every two positive-density
   phase points. It implies convexity in momentum and monotonic decrease in
   density. At zero density the paper uses the limit extension, not an arbitrary
   real-valued assignment (lines 384–414); in the simple power-growth case the
   displayed bounds extend to zero by the stated limiting argument (lines
   499–512). This extension must be distinguished from a predicate that itself
   imposes finite bounds at zero.
4. For weak growth, `onH.weakgrowth` (lines 477–488) retains the same coercive
   upper-at-zero-momentum and lower bounds but uses a continuous majorant of
   the momentum derivative. The main weak theorem also assumes
   `V ∈ L^((β+1)/β)` (lines 327–329). Its exponents are `β̄=β+1` and
   `γ̄=α(β+1)/β` (lines 490–495).
5. Proposition `prop:boundsHepsilon` (lines 1781–1817), for `0<ε≤1`, gives a
   lower bound on `H^ε` and a bound on `D_pH^ε·p-H^ε` using constants independent
   of `ε`, whereas its derivative upper bound may use `C_ε`. Taking the original
   Hamiltonian at zero momentum in the infimal convolution also preserves an
   upper-at-zero bound. The source reuses the letter `C`; Remark `rmk:onC`
   (lines 369–371) explicitly allows constants to increase between estimates.
6. The uniform-estimate theorem `thm:apriori-weak.power.growth` (lines
   1881–1895) quantifies over solutions of the regularized variational problem
   from `thm:strongAepsi.delta`. It bounds the density and Sobolev norms by one
   positive constant independent of `ε`. Its proof invokes the earlier proof
   (lines 1190–1275), replacing the Hamiltonian lower bound and the convexity
   coercivity estimate. Thus two separately supplied positive constants for
   the coercivity bounds can serve this argument without giving the derivative
   growth constant uniformity. The source does not print a named two-field
   coercivity bundle; any such bundle must be presented as a project extraction,
   not as the complete power-growth assumption.

## Source against note

The note's Statement defines exactly the two selected inequalities, with
`c>0`, `α>1`, `β>0`. Its Why it matters and Fidelity sections explicitly identify
this as the coercive part of the simple power-growth hypothesis and explain
why the derivative bound has a separate role. It does not claim to define all
of `onH.powergrowth`: regularity, monotonicity and derivative growth are not
asserted by this predicate. The distinction is mathematically appropriate for
the cited uniform estimate. No main existence or compactness theorem is being
replaced by this definition.

The source allows the same letter `C` to denote different enlarged constants.
The note's fixed `c` packages a common constant for the two quantitative
bounds; it is fixed before all phase points. This is not a claim that it equals
the constant in a separate derivative bound. The finite-dimensional sup norm
and cube setting are disclosed in both Statement and Fidelity. The following
check justifies the permitted concrete reformulation (plan.md, section 14).

For `d≥1`, write `s=‖p‖∞` and `e=|p|₂`; then
`s≤e≤sqrt(d)*s`. Since `α>1`, a Euclidean lower bound with constant `c`
implies the sup-norm lower bound with the same constant. Conversely a sup-norm
lower bound gives
`H≥e^α/(c*d^(α/2))-c*(m^β+1)`.
Increasing the common constant to `c'=c*max(1,d^(α/2))` yields the Euclidean
version of both bounds: `m^β≥0` makes `-m^β/c+c` increase with positive `c`,
and the lower expression decreases with positive `c`. Thus the class obtained
after existentially choosing a constant is unchanged, though the literal
numeric constant need not be. For `d=0`, both norms are zero and the cube is
the single point with mass one, so the two interpretations coincide directly.
The definition is useful for the two split-constant estimates named by the
note; the generalization is not ornamental.

No periodicity or regularity is silently inferred from this predicate. A
torus Hamiltonian is read on its half-open fundamental cell; extending its
values outside that cell has no effect on either inequality. At zero density
this predicate makes no claim at all. That agrees with the positive-density
formulas cited as its source, without confusing them with the source's
separately justified extension to zero.

## Note against Lean, including the constructor

Inspected `lean/MFG/Spec/Weak/PowerGrowthOperator.lean:72` and the current
compiled export of both named declarations. `CoercivityBounds` is a `Prop`
structure with exactly the five fields listed below, and `.mk` takes exactly
their five proofs. Its only other parameters are `d,H,c,α,β`; the constructor
makes those implicit. There is no inherited hypothesis or hidden field.

`Point d` is `Fin d → ℝ`; `UnitCube d` is the product of `[0,1)` intervals;
`cubeMeasure d` is restricted Lebesgue measure
(`lean/MFG/Spec/Systems/PowerGrowth.lean:42`, `:57`, `:61`). These are the entire
additional local definition closure of the two targets. They contain no
project-defined bundle with additional premises.

| Binder or hypothesis | Classification | Comparison |
|---|---|---|
| `d : ℕ`, in the structure and implicitly in `.mk` | standing | Source finite-dimensional torus convention; the zero-dimensional case is harmless as checked above. |
| `H : Point d → Point d → ℝ → ℝ`, explicit in the structure and implicit in `.mk` | ruled (plan.md, section 14, The setting) | Concrete cube representation and total real-density function; only positive-density values on the cube are tested. |
| `c : ℝ`, explicit in the structure and implicit in `.mk` | source | Fixed common constant for the two source inequalities. |
| `α : ℝ`, explicit in the structure and implicit in `.mk` | source | Source momentum exponent. |
| `β : ℝ`, explicit in the structure and implicit in `.mk` | source | Source density exponent. |
| `H_zero_momentum_upper` field / constructor proof | source | Upper bound at zero momentum, with the same signs, reciprocal and additive constant. |
| `x : Point d` in `H_zero_momentum_upper`, quantified almost everywhere for `cubeMeasure d` | standing | Almost every spatial point; one exceptional set for every positive density. |
| `m : ℝ` in `H_zero_momentum_upper` | source | Every density in the source domain. |
| `0 < m` premise in `H_zero_momentum_upper` | source | Precisely the source's strictly positive density domain. |
| `H_lower` field / constructor proof | ruled (plan.md, section 14, The setting) | Source coercive inequality in the disclosed equivalent sup norm, justified above. |
| `x : Point d` in `H_lower`, quantified almost everywhere for `cubeMeasure d` | standing | Almost every spatial point, before all phase-point quantifiers. |
| `p : Point d` in `H_lower` | source | Every momentum. |
| `m : ℝ` in `H_lower` | source | Every density in the source domain. |
| `0 < m` premise in `H_lower` | source | No zero- or negative-density claim. |
| `hc : 0 < c` field / constructor proof | source | Strict positivity from `onH.powergrowth`; now part of the predicate itself. |
| `hα : 1 < α` field / constructor proof | source | Strict momentum-exponent bound from `onH.powergrowth`. |
| `hβ : 0 < β` field / constructor proof | source | Strict density-exponent bound from `onH.powergrowth`. |
| `d : ℕ` parameter of `Point`, `UnitCube`, `cubeMeasure` | typing | Reuses the same finite spatial dimension in the coordinate and measure definitions. |
| Coordinate index `i : Fin d` in `Point d` and the product defining `UnitCube d` | typing | Indexes the finitely many real coordinates and unit intervals; adds no analytic hypothesis. |

The two almost-everywhere fields can be combined on the intersection of their
two full-measure sets. Consequently they have exactly the note's common
almost-everywhere spatial quantifier, followed by all required `p,m`.
Neither changes the order to a null set depending on `p` or `m`.

The logged change is `docs/SPEC_CHANGES.md:1252`: the three parameter
conditions were inserted on 15 December 2026, with the two inequalities
unchanged. This audit checks those fields directly; it does not rely on the
reported conclusions of previous audits and did not open those comparisons.

## Separate definition checks

- **Body — PASS.** The two inequalities and the three parameter conditions
  are exactly the definition printed in the note, and their conjunction
  extracts the cited coercive part of the source assumption.
- **Carrier/type — PASS.** This is a proposition on a Hamiltonian and fixed
  real parameters, not a witness-selecting operation. Coordinates, measure,
  sup norm and positive-density domain are explicit. Although the source
  existentially supplies growth parameters, fixing them as predicate
  parameters is the standard way to express the individual conditions; no
  global existence of such parameters is asserted for arbitrary `H`.
- **Independence of representatives — PASS.** There is no quotient
  representative in the definition. Changes to `H` outside the cube, at
  nonpositive densities, or at all phase points over a common spatial null
  set leave it unchanged. A common spatial null set matters: the predicate
  does not permit independently varying exceptional sets for each momentum.
- **Characterization — PASS.** Necessity is projection of the five fields;
  sufficiency is `.mk` applied to the five proofs. Thus the predicate is
  equivalent to exactly the note's five conditions, not merely compatible
  with them. It intentionally does not characterize monotonicity or all of
  simple power growth, which the note names separately.
- **Arbitrary choice — PASS.** Neither declaration uses `Classical.choose`,
  a supremum, an arbitrary representative or a zero fallback. The imported
  operator `A` is not in these targets' definition closure.

## Vacuity, junk values, readability and scope

There is an explicit mathematical witness for every `d`, `α>1`, `β>0`:
`c=1`, `H(x,p,m)=‖p‖∞^α-m^β`. At `p=0` the left side is `-m^β`, at most
`-m^β+1`; the lower inequality is
`‖p‖∞^α-(m^β+1) ≤ ‖p‖∞^α-m^β`. Both hold pointwise. This witness is for the
coercivity predicate only; in dimensions above one the sup-norm Hamiltonian
need not satisfy the separate differentiability hypothesis, which this note
does not assert. The theorem `coercivityBounds_of_powerGrowth` at
`lean/MFG/Weak/PowerGrowthAprioriSplit.lean:46` also directly projects the
five fields from the full growth data. No new Lean witness was compiled in
this read-only audit.

This does not assert that every positive `c` admits such a Hamiltonian. At
`p=0` the two inequalities force `(1/c-c)*m^β ≤ 2*c` for every positive `m`;
therefore `0<c<1` is impossible by taking `m` large. That is already implicit
in the source's two bounds with a common constant and causes no mismatch:
one may enlarge the source constant, and the explicit `c=1` examples show
that the defined class is nonempty. The parameter conditions alone are not
being presented as an existence theorem.

`hc` excludes both the totalized `1/0` case and negative coercivity constants.
Since `α>1`, the norm power at zero is the ordinary zero. Since `m>0`,
the density powers have their usual real meaning; `β>0` is retained as part
of the intended growth assumption. The predicate neither differentiates
nor integrates anything, so no `fderiv` or nonintegrable-integral fallback
can make it true. The cube measure is not zero, even when `d=0`.

All conditions have standard mathematical readings. No unused Banach-space
generality, loss of a relevant exponent endpoint, density/support assumption,
scalar-dual identification, vector-valued compactness assertion, or inference
of weak compactness from `L¹` boundedness occurs. This definition is not a weak
target standing in for a source theorem. There is no theorem constant or
existential conclusion whose dependence could be hidden; all its parameters
are explicit. The constructor is the introduction rule for the proposition.

## Mechanical check and verdict

The existing export was current (`export_current` returned true), so
`mfg.py coherence` used it without rebuilding. It printed no warning about a
parameter-free `Prop`, and no target-specific problem. Its exit status was 1
solely because `docs/ledger.csv` is out of date; it also printed the global
informational count of 368 upstream declarations lacking notes. Neither is
evidence of a defect in these definitions, and neither file was changed.

Verdict: PASS

The current definition and constructor faithfully characterize the two
disclosed coercivity bounds, including the necessary positivity and exponent
conditions. The cube/sup-norm presentation is explicit and its effect on
constants is justified above. No counterexample to the current predicate's
claimed characterization was found.

Form validation: `mfg.py audit-form` accepts this comparison. No audit record,
approval, source file, note or git history was changed.
