# Fidelity audit: Ito-Class-W

## Source premises reconstructed before reading the note or Lean

Source: Øksendal, *Stochastic Differential Equations*, sixth edition,
`literature/books/foundations/Oksendal2003.pdf`, bibliography key `MR2001996`
(checked in `bibliography/mfgv10_nn.bib`). The source works on a probability
space (Ω, F, P), with nonnegative real time and real or finite-dimensional
Euclidean random variables. Section 2.2, Definition 2.2.1, pp. 12–15, specifies
Brownian finite-dimensional laws; a continuous version can be chosen.
Definition 3.1.3, p. 25, defines adaptedness relative to an increasing family
of sub-σ-algebras. The natural Brownian filtration includes null sets.
Section 3.3, pp. 34–35, permits a larger filtration H provided B remains
an H-martingale; integrands must be adapted to this same H.

Definition 3.3.2, p. 35: for fixed finite endpoints S ≤ T, W_H(S,T) consists of jointly measurable real processes f, H-adapted, with ∫_S^T f(s,ω)² ds finite for P-almost every ω. W_H is the intersection over every T > 0 of W_H(0,T). No finite expectation of this energy is required. Each horizon has an almost-sure qualification; monotonicity and integer horizons give a common full-measure set for all horizons. The filtration is admissible for the Brownian integrator in the surrounding construction.

This source reconstruction was written before opening the note body or any
of the seven target Lean declarations.

## Source against note; note against Lean

`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:52` is exactly the
three-condition class described by the note. The cited definition is on printed
p. **35**, not p. 34 as the Fidelity paragraph says; p. 34 contains (ii)′.
This is a locator correction, not a change to the mathematical statement.
The probability-space context and admissibility of B are factored out: the
note explicitly defines the integrand class for a supplied filtration and
measure, and calls for filtered Brownian hypotheses in integral theorems.
No integral against B occurs in this target, so that separation cannot give a
spurious stochastic integral here.


## Binder and hypothesis inventory

Rows cover the definition and its listed constructor/projections; repeated
implicit parameters retain the same classification. Nested project bundles
are expanded explicitly.

| Binder or hypothesis | Classification | Meaning or justification |
|---|---|---|
| `Ω : Type*` | source | The sample space, arbitrary; its universe level is only typing. |
| `mΩ : MeasurableSpace Ω` | source | The ambient σ-algebra F. |
| `ℱ : Filtration ℝ≥0 mΩ` | source | The specified increasing history H. |
| `ℱ.seq` | source | One sub-σ-algebra for every nonnegative time. |
| `ℱ.mono'` | source | For every s ≤ t, H_s ⊆ H_t. |
| `ℱ.le'` | source | For every t, H_t ⊆ F. |
| `P : Measure Ω` | ruled (plan.md, section 14) | General-measure formulation of the integrand class; proof sketch below. |
| `S : ℝ≥0` | source | Fixed lower endpoint. |
| `T : ℝ≥0` | source | Fixed upper endpoint; the source and note discuss S ≤ T. |
| `f : ℝ≥0 → Ω → ℝ` in the set comprehension | source | An actual real process, not an L² equivalence class. |
| `Measurable (Function.uncurry f)` | source | Condition (i), product measurability on all nonnegative time. |
| `Adapted ℱ f` | source | Condition (ii)′ b), every time section is H_t-measurable. |
| `∀ᵐ ω ∂P, ∫⁻ t, ENNReal.ofReal (f t ω ^ 2) ∂timeVolume S T < ∞` | source | Condition (iii)′; ω is almost surely quantified and t is the integration variable. |
| `timeVolume` endpoint arguments S,T and time integration variable t | typing | Comap Lebesgue measure to ℝ≥0, then restrict to Icc S T. |

## Definition checks

- **Body: PASS.** Three conjunctions reproduce the stated class, including the
  square, the interval, global adaptedness and the almost-sure qualification.
- **Carrier/type: PASS.** A set of raw real processes is necessary: W need not
  be a subset of L²(dt⊗P). The general-measure version is explicitly stated.
- **Representative independence: PASS.** There is no quotient representative
  in the definition. It intentionally tests the given function's measurability
  and adaptedness. Arbitrary a.e. modifications need not preserve these exact
  properties and the note does not claim otherwise.
- **Characterization: PASS.** On the source's probability space with an
  admissible H, these are exactly (i), (ii)′ b), and (iii)′. Admissibility of
  the integrator remains the separately disclosed context, not a claim that
  every filtration carries a Brownian motion.
- **Arbitrary choice/junk: PASS.** No `Classical.choose`, conditional fallback,
  or Bochner integral occurs. The nonnegative lower integral records infinity
  as infinity; `ENNReal.ofReal` cannot discard a negative value because f² ≥ 0.

For the section-14 generalization, joint measurability gives measurable time
sections; their nonnegative square has a well-defined extended integral
against finite-interval Lebesgue measure. Its finiteness is meaningful P-a.e.
for any P and uses no normalization or finiteness of P. Thus the same three
conditions define precisely the same measure-theoretic integrand class for
arbitrary measures. This serves the general-measure integrability interface;
it asserts no Brownian existence or stochastic isometry for such measures.

The zero function witnesses nonemptiness for every filtration and P. On a
probability space with an H_0-measurable finite random variable Y having
infinite second moment, f(t,ω)=Y(ω) belongs to W on a finite interval, even
though E∫f² is infinite: the essential W-versus-V distinction is retained.
For S=T the time measure is zero but joint measurability and adaptedness
remain. For S>T the total Lean definition uses the empty interval; no
oriented stochastic integral is asserted. The note's range is S≤T.
Readability is standard; no weak theorem is substituted. The compact-support,
L∞-duality, weak-L¹-compactness and target-Banach traps do not arise.

## Mechanical checks and audit scope

The existing export's signatures were compared with the current source text.
I ran the exact `coherence.disguised_theorems` routine used by `mfg.py coherence`
on this note's exported declaration closures: no zero-argument Prop warnings.
The companion `coherence.unclosed_tasks` routine, using the existing ledger,
also reported none. This read-only route avoided `coherence`'s automatic export
rebuild and record reads. No proof build, new kernel check, audit recording or
other auditor's comparison was used. The result is a statement-fidelity audit,
not evidence that the related challenges are proved. The comparison form is
checked with `mfg.py audit-form`.

Verdict: PASS
The class faithfully expresses the source's integrand conditions in the
explicitly stated general-measure setting. Correct the printed-page locator
from 34 to 35 when the note is next edited.
