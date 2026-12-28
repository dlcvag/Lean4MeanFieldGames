# Independent fidelity comparison (codex, 2026-11-27)

## Source reconstruction, recorded before reading the note body or Lean

Only citation metadata was consulted to locate sources. No other system's comparison or seeded-test answer was read. Bibliography keys were checked against `bibliography/mfgv10_nn.bib`; the Brezis key ending in 2010 identifies the 2011 Springer book in `literature/books/foundations/Brezis2011.pdf`.

Standing conventions: real scalars; continuous linear dual E'; weak convergence means convergence against every member of that dual, not weak-star convergence. Norm convergence uses the original norm. Chapter 3 works with Banach spaces unless explicitly stated otherwise. Brezis §3.5, Theorem 3.17, gives the weak compactness characterization; Proposition 8.1(b), p. 204, uses reflexivity of a two-factor product. I have not located a separately numbered arbitrary finite-product theorem in Chapter 3. The finite-product consequence quantifies over any finite index set I and any family of real reflexive Banach spaces E_i, with the maximum norm on ∏ E_i. The empty product is the zero space and is included. Finiteness is essential: the unrestricted supremum-norm product of copies of ℝ contains the nonreflexive space ℓ∞. The finite dual and bidual split coordinatewise, so each bidual element has a representing tuple.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe parameter(s) | typing | Type universes do not restrict the mathematical spaces. |
| ι : Type* | ruled | Arbitrary index set for the finite-product extension; plan.md section 14 and proof below. |
| [Fintype ι] | ruled | Finite family generalization of the source product principle, including empty families; plan.md section 14. |
| E : ι → Type* | ruled | Possibly different real spaces at each index; plan.md section 14 and proof below. |
| [∀ i, NormedAddCommGroup (E i)] | standing | Each coordinate carries its normed additive structure. |
| [∀ i, NormedSpace ℝ (E i)] | standing | Real normed scalar structures in every coordinate. |
| hE : ∀ i, Surjective J_(E i) | source | Reflexivity of every factor in the product principle. |
| i : ι, in the instance families and hE | typing | Indexes exactly the stipulated finite family. |
| Φ : (∏ i E_i) double continuous dual, unfolded conclusion | source | Arbitrary bidual functional of the product. |
| x : ∏ i E_i representing Φ, unfolded existential | source | One representing tuple for each Φ. |

Verdict: PASS

## Source against note; note against Lean

The note calls this a standard fact and does not falsely name a printed theorem. Brezis uses the two-factor fact in Proposition 8.1(b), p. 204; the finite-family statement is its elementary generalization, not a verbatim numbered quotation. I justify that generalization under plan.md section 14 below. The use for finite gradient tuples is identified. A precise locator and an explicit description as the finite-family extension would improve the Fidelity paragraph.

The production theorem `reflexive_pi` in `Reflexive.lean` and its independent challenge agree. `Fintype ι` imposes finiteness, not nonemptiness, equal factors, or a fixed dimension. The Pi norm is the maximum norm described in the note. Each surjective canonical evaluation map implies completeness of its coordinate space, so no completeness premise is missing.

## Independent proof of the generalized setting

Given Φ∈(∏ E_i)'', compose it with precomposition by the i-th coordinate projection to obtain Φ_i∈E_i''. Choose x_i with J_i x_i=Φ_i. Every functional h on the finite product is the finite sum of its restrictions h_i along coordinate injections, followed by coordinate projections. Thus Φ(h)=Σ_i Φ_i(h_i)=Σ_i h_i(x_i)=h(x). All coordinate maps and the finite sum are bounded for the maximum norm. This proves the extension to arbitrary finite families. For the empty family the product is the zero space and both sums vanish. This is reusable finite-product functional analysis allowed by plan.md section 14, not an unproved extrapolation from notation.

## Definitions, witnesses and traps

There is no project-defined bundle. The witness tuple depends on Φ and the family; it is not a single universal tuple. Classical selection of its coordinates does not change the canonical bidual map or any definition. There is no asserted uniform bound across varying families.

Finite families of copies of ℝ witness non-vacuity; the empty case is correctly included. An infinite product is deliberately excluded: the bounded sequences of real numbers with sup norm form nonreflexive ℓ∞. There is no junk value of a maximum over an empty index set causing a false theorem: the empty product really has exactly one element and norm zero. No integral, derivative, quotient representative or division occurs. Neither vector-valued duality nor L1 sequential compactness is being assumed. The target is the full stated finite-product permanence property.

## Mechanical warnings and audit limits

`python3 tools/mfg.py coherence` completed with no warning naming this statement and no zero-argument Prop warning for its closure. It exited 1 because the built book edition and `docs/ledger.csv` are out of date. The three task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; the aggregate notice reported 388 upstream declarations without notes. Those are not hidden hypotheses of this theorem. Nothing was regenerated. This is a fidelity audit, not a new kernel replay or proof approval; the actual production and challenge texts were inspected. No other comparison was read.

Final mechanical cross-check: the production and challenge declaration signatures are textually identical after whitespace normalization. The repository's `comparison_verdict` and `comparison_table_problems` validators accept this report's single verdict and binder table. These are read-only checks, not audit-recording commands.
