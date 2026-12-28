# Weak-Sequential-Compactness — codex fidelity comparison

Date: 2026-11-27.

Source reconstruction (recorded before opening the production Lean or challenge)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), 3.18, p. 69; proof p. 76; checked in `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` points to this 2011 book; the key suffix is not its publication year. PDF page numbers are printed page numbers + 15.

Standing setting: E is an arbitrary real Banach space (section 3.2, printed p. 57; real scalars are used throughout). E′ is the continuous real linear dual with its operator norm. Weak convergence means convergence against every member of E′, and weak-* convergence means convergence at every x in E (pp. 57–58, 62–63). Assume E is reflexive: the canonical evaluation embedding J:E→E′′ is surjective (p. 67). For every norm-bounded sequence u_n in E there exist a strictly increasing index map k:ℕ→ℕ and x in E such that φ(u_{k(n)})→φ(x) for every φ in E′. The same k and x work for all φ; no separability assumption is imposed.

Order disclosure: citation metadata/Fidelity citation lines were used to locate the source before this reconstruction; the complete note, production Lean, and challenge were not opened until afterward.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| universe level | typing | Allows the carrier to live in any universe. |
| `X : Type*` | source | Arbitrary carrier of the source space. |
| `NormedAddCommGroup X` | standing | Normed additive structure of the source Banach space. |
| `NormedSpace ℝ X` | standing | Real scalar multiplication, compatible with the norm. |
| `hX : Surjective (inclusionInDoubleDual ℝ X)` | source | Reflexivity means surjectivity of the canonical evaluation map. |
| `SeparableSpace (StrongDual ℝ X)` | ruled | Restricted-case decision in plan.md section 7, “Restricted statements and project lemmas,” decided 22 November 2026; expressly disclosed in Statement and Fidelity. |
| `u : ℕ → X` | source | Arbitrary sequence. |
| `hu : IsBounded (range u)` | source | Uniform norm boundedness of all sequence terms. |
| `x : X` in the conclusion | source | One existential weak limit, chosen before testing functionals. |
| `φ : ℕ → ℕ` in the conclusion | source | One existential subsequence map, chosen before testing functionals. |
| `StrictMono φ` | source | The subsequence index is strictly increasing. |
| `f : StrongDual ℝ X` in the conclusion | source | Every functional uses the same x and φ. |
| `n : ℕ` in the conclusion | typing | Sequence index for the selected subsequence. |

Verdict: PASS

Source against note. Theorem 3.18 is stronger: it does not assume that X′ is separable. This note's Statement explicitly says “X′ is separable,” and its Fidelity explicitly says this is an extra assumption and proves less than Brezis. It therefore qualifies under the restricted-case decision in plan.md section 7. This pass is for that disclosed restricted case, not full coverage of Theorem 3.18. The Fidelity's suggestion that removing the assumption remains future work is stale: `ReflexiveGeneral.lean` already has a broader theorem. That status sentence does not change this statement's declared scope.

Note against Lean. The canonical embedding is specifically `NormedSpace.inclusionInDoubleDual`, whose body is evaluation: J(x)(f)=f(x). It is not an arbitrary isomorphism X≅X′′. There is no missing completeness condition: J is an isometry by Hahn–Banach, X′′ is Banach, and surjectivity transports completeness back to X. Thus the source's Banach premise follows. The same strictly increasing φ and same x are selected before the universal quantifier over all f.

Independent proof and restriction check. Embed the bounded sequence into a bounded ball of X′′. Banach–Alaoglu and separability of X′ make this ball weak-* compact metrizable, hence sequentially compact. Pull the selected limit back through surjective J. Evaluation against any f∈X′ yields the stated convergence. This proves the restricted case without imposing separability of X as an additional assumption. The restriction is real: a Hilbert space ℓ²(I) with uncountable I is reflexive but has nonseparable dual, and still satisfies Brezis's theorem.

Witness dependencies. x and φ may depend on X and the entire sequence; they cannot depend on the later test f. `StrictMono` excludes repeating a fixed index. No bound is claimed to depend only on an exponent or dimension.

Vacuity, definitions, and junk. X=ℝ, u_n=1, x=1 and φ(n)=n give a nonzero satisfying example. The surjectivity predicate has the source's meaning, and no incomplete-space counterexample is admitted. All norms and pairings are genuine; there are no integrals, derivatives or divisions. There is no assertion that boundedness suffices in L¹. Readability is standard; the target is a disclosed compactness theorem for a restricted setting, not a weaker lemma masquerading as the full source.

Definitions and closure. `StrongDual ℝ E` is the continuous real linear dual with the operator-norm topology, not the weak-* topology. Weak convergence is expressed explicitly by testing every functional; weak-* convergence explicitly tests every vector. These have the bodies, carriers, and universal quantifiers in Brezis. They do not depend on representatives or arbitrary witnesses. The exported statement closure contains the target theorem only: no project-defined bundle, additional field, or argument-free proposition is hidden in it. These are theorems, not definition notes, so separate definition verdicts are not applicable.

Mechanical checks. `python3 -B tools/mfg.py coherence` emitted no warning or failure naming this note, and no argument-free-Prop warning for its closure. The global command exited 1 because the built book edition is out of date, and also printed three unrelated paper-task warnings and an aggregate notice of 388 undocumented upstream declarations; that is not a passing global coherence result. The production and challenge exported statement expressions are identical, and the actual source signatures and note's displayed signature agree. This audit does not claim a new Lean build or kernel replay.

