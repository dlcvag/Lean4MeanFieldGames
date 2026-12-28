# Fidelity comparison: Convolution-Compactness

Auditor: codex (OpenAI), 2026-11-23. This is an independent fidelity comparison, not an audit record.

## Source premises, recorded before reading the note body or Lean

Only the note citation metadata was used to locate the source before this section was written. The checked source is `literature/books/foundations/Brezis2011.pdf`, H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), matching bibliography key `brezisFunctionalAnalysisSobolev2010` despite the key suffix.

Corollary 4.28, printed p.114 (PDF p.129): fix a real-valued G in L1(R^N). For every 1 <= p < infinity and every bounded subset B of Lp(R^N), put F=G*B. For every Lebesgue-measurable Omega with finite measure, the restrictions F|Omega have compact closure in Lp(Omega). Omega need not be bounded or open. There is no tightness hypothesis on B and no compact-support hypothesis on G. The convolution family is locally relatively compact, not necessarily relatively compact in all of Lp(R^N). The proof uses uniform translation continuity from ||tau_h G-G||_1 times a bound for B. The only witnesses in a sequential rendering (subsequence and limit) can depend on G, B, Omega and the chosen sequence.

## Verdict and comparisons

Verdict: PASS

Source to note: both say arbitrary bounded Lp families, a fixed L1 kernel, and restriction to an arbitrary measurable set of finite measure. Boundedness or openness of Omega is not assumed. Note to Lean: `lean/AnalysisBase/Lp/KolmogorovRieszCorollaries.lean:542` and `Challenges/AnalysisBase/Lp/KolmogorovRieszCorollaries.lean:44` have the same signature. The proof argument to the final `toLp` really is `(hconv i).restrict Ω`, so the closure and compactness take place in Lp with measure `volume.restrict Ω`, not in global Lp. Indexing a set by a family loses nothing: use the elements of the set as the index type.

The Fidelity section's locator says section 4.5, but the printed page and Corollary 4.28 are correct; the corollary precedes the section 4.5 exercises and belongs to section 4.4. This is a minor bibliographic locator error, not a change to the statement.

## Binder classification

| Binder or hypothesis | Classification | Source and meaning |
| --- | --- | --- |
| Universe level of `ι` | typing | Enables an arbitrary indexing set. |
| `d : ℕ` | standing | Euclidean dimension in chapter 4. |
| `p : ℝ≥0∞` | source | Source Lp exponent. |
| `[Fact (1 ≤ p)]` | source | Packages the source lower bound. |
| Field `Fact.out : 1 ≤ p` | source | The package contains only that inequality. |
| `hp_top : p ≠ ⊤` | source | Corollary 4.28 explicitly assumes finite p; the endpoint fails for arbitrary finite-measure Omega, as checked below. |
| `G : EuclideanSpace ℝ (Fin d) → ℝ` | source | The fixed scalar convolution kernel. |
| `hG : Integrable G volume` | source | G in L1. |
| `ι : Type*` | typing | An arbitrary set B written as an indexed family. |
| `u : ι → EuclideanSpace ℝ (Fin d) → ℝ` | source | Representatives of the members of B. |
| `hu : ∀ i, MemLp (u i) p volume` | source | Each family member is in Lp. |
| Bound `i` in `hu` and the two ranges | typing | Quantifies over every family member. |
| `h_bdd : Bornology.IsBounded (range ...)` | source | Norm boundedness of the family B in Lp, not pointwise boundedness. |
| `Ω : Set (EuclideanSpace ℝ (Fin d))` | source | Arbitrary restriction set. |
| `hΩ_meas : MeasurableSet Ω` | source | The source requires measurability. |
| `hΩ_fin : volume Ω < ⊤` | source | The source requires finite measure. |
| Existential `hconv : ∀ i, MemLp (G ⋆ u i) p volume` | source | Convolution is in Lp (also the first sentence of the source proof); this is concluded, never assumed. |

There are no project-defined bundles in this signature. Canonical Euclidean/Lp instances supply the usual topology and norm.

## Definitions and non-vacuity

- Body: PASS. Convolution is the ordinary integral, and `MemLp.toLp` embeds an a.e. measurable function of finite extended Lp norm into the a.e. quotient. The pinned definition of `toLp` was inspected in `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`; it uses `AEEqFun.mk` and a proof of finite norm.
- Carrier/type: PASS. `h_bdd` uses the global Lp norm, while the conclusion uses the restricted measure. The latter is a complete Lp space for 1<=p, so compact closure has the expected relative-compactness meaning.
- Representatives: PASS. `toLp_eq_toLp_iff` identifies exactly a.e.-equal functions. Restriction preserves a.e. equality. Changing the proof `hconv` cannot change the element of Lp.
- Characterization: PASS. `IsCompact (closure (range ...))` is precisely relative compactness of the full restricted family; it does not merely give convergence for one chosen sequence or assume the desired compactness.
- Choice/junk: PASS. The conclusion supplies `hconv` before quotient formation, and the source hypotheses imply convolution integrability a.e. by Young. Finite `eLpNorm` excludes infinite norms masquerading as zero through `toReal`; no such coercion occurs in the statement. The empty index set and null Omega are legitimate trivial cases, while singleton nonzero families on balls give nontrivial inhabited hypotheses.

Independent proof sketch: Young bounds the family by ||G||1 times its common Lp bound. The translated difference has Lp norm bounded by ||tau_h G-G||1 times that same bound, uniformly in i. L1 translation continuity and the local Kolmogorov–Riesz theorem give compactness on every finite-measure measurable Omega. This includes p=1 and does not assert that arbitrary bounded L1 families have weakly convergent subsequences. Scalar targets avoid any missing vector compactness assumption. In dimension zero the target Lp is finite-dimensional and bounded families are relatively compact.

## Endpoint and parameter checks

The omitted p=infinity is not a valid extension for the source's general Omega. For example on ℝ let G=1_[0,1], let u_n=1_[4n-1,4n+1], n>=1, and let Omega be the union of intervals I_n=[4n,4n+2^(-n-2)]. Then Omega has finite measure and the u_n are uniformly bounded in L∞. On I_n, G*u_n is at least 1-2^(-n-2)>=7/8, whereas G*u_m=0 for m!=n. Consequently the restrictions are pairwise separated by at least 7/8 in L∞(Omega), and have no compact closure. This verifies the need for the finite-exponent hypothesis in the cited source; the note could usefully include this explanation alongside its finite-p citation. For bounded Omega the endpoint may hold by Arzelà–Ascoli, but that would be a differently scoped statement.

No numerical constant is asserted in the conclusion. The proof certificate hconv may depend on the supplied family, kernel and exponent but cannot select different convolution values. Any finite cover, or subsequence extracted from compactness, may depend on G, the bounded family, Omega and the requested accuracy/sequence; it is never claimed uniform in those parameters. This matches the source.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` emitted no warning for this declaration, and no zero-argument `Prop` warning in its definition closure. The command exited 1 because the generated book edition is out of date; its three task-status warnings concern GPSM15/16, and its aggregate upstream-note backlog is unrelated to a mathematical hypothesis here. No generated file was refreshed. This comparison checks the source, note, production signature, independent challenge signature and the relevant definition bodies; it does not claim a new build, kernel replay or recorded approval. No other auditor's comparison or seeded expected verdict was read.
