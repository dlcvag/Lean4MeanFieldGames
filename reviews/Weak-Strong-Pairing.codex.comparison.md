# Weak-Strong-Pairing — codex fidelity comparison

Date: 2026-11-27.

Source reconstruction (recorded before opening the production Lean or challenge)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), 3.5(iv), p. 58; checked in `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` points to this 2011 book; the key suffix is not its publication year. PDF page numbers are printed page numbers + 15.

Standing setting: E is an arbitrary real Banach space (section 3.2, printed p. 57; real scalars are used throughout). E′ is the continuous real linear dual with its operator norm. Weak convergence means convergence against every member of E′, and weak-* convergence means convergence at every x in E (pp. 57–58, 62–63). For every u_n in E, x in E, φ_n in E′ and φ in E′, assume u_n converges weakly to x and ||φ_n−φ||→0. Then φ_n(u_n)→φ(x). No separately assumed uniform bound occurs.

Order disclosure: citation metadata/Fidelity citation lines were used to locate the source before this reconstruction; the complete note, production Lean, and challenge were not opened until afterward.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| universe level | typing | Allows the carrier to live in any universe. |
| `E : Type*` | source | Arbitrary carrier of the source space. |
| `NormedAddCommGroup E` | ruled | Real normed-space setting; completeness is dropped under plan.md section 14, justified below. |
| `NormedSpace ℝ E` | standing | Real scalar multiplication, compatible with the norm. |
| `u : ℕ → E` | source | Arbitrary vector sequence. |
| `x : E` | source | Its weak limit. |
| `hweak` | source | Convergence of every continuous linear functional on u. |
| test `g : StrongDual ℝ E` inside `hweak` (named `f` there) | source | Universally quantified independently of the later sequence f. |
| `f : ℕ → StrongDual ℝ E` | source | Arbitrary sequence of continuous linear functionals. |
| `f₀ : StrongDual ℝ E` | source | Specified norm limit of those functionals. |
| `hf : Tendsto f atTop (𝓝 f₀)` | source | Norm convergence on StrongDual. |
| `n : ℕ` in the sequences | typing | Common sequence index in the diagonal pairing. |

Verdict: PASS

Source against note. Proposition 3.5(iv) is stated for Banach E; the note expressly generalizes to real normed E, as allowed by plan.md section 14. Its two convergence assumptions and the scalar paired limit are unchanged.

Independent proof of the generalization. E′ is Banach for every normed E. The maps J(u_n) on E′ are pointwise bounded by weak convergence, so uniform boundedness and Hahn–Banach imply M=sup_n||u_n||<∞. Then

|f_n(u_n)−f₀(x)| ≤ ||f_n−f₀|| M + |f₀(u_n)−f₀(x)| → 0.

Neither step needs E complete. This generality is useful for the shared normed-space limit-passage interface.

Note against Lean and dependencies. `StrongDual` carries its operator norm, so `hf` is exactly strong dual convergence. The nested test variable in `hweak` is universal; it is not the same binder as the sequence f. The scalar limit is f₀(x), with no existential choices or freely varying constants in the conclusion. The proof's M depends on the vector sequence only.

Vacuity and junk. In E=ℝ, take u_n=x=1 and f_n=f₀=id; all assumptions hold and the paired limit is 1. No totalized integral, derivative, liminf, or reciprocal appears.

Readability, strength, and known traps. The full diagonal pairing is claimed. Replacing `hf` by weak-* convergence would be false: in ℓ², u_n=e_n and f_n(y)=⟨e_n,y⟩ are both weakly/weak-* null but f_n(u_n)=1. The formal statement correctly keeps norm convergence of f_n. No support, L∞-dual, or vector-valued-Lp issue arises.

Definitions and closure. `StrongDual ℝ E` is the continuous real linear dual with the operator-norm topology, not the weak-* topology. Weak convergence is expressed explicitly by testing every functional; weak-* convergence explicitly tests every vector. These have the bodies, carriers, and universal quantifiers in Brezis. They do not depend on representatives or arbitrary witnesses. The exported statement closure contains the target theorem only: no project-defined bundle, additional field, or argument-free proposition is hidden in it. These are theorems, not definition notes, so separate definition verdicts are not applicable.

Mechanical checks. `python3 -B tools/mfg.py coherence` emitted no warning or failure naming this note, and no argument-free-Prop warning for its closure. The global command exited 1 because the built book edition is out of date, and also printed three unrelated paper-task warnings and an aggregate notice of 388 undocumented upstream declarations; that is not a passing global coherence result. The production and challenge exported statement expressions are identical, and the actual source signatures and note's displayed signature agree. This audit does not claim a new Lean build or kernel replay.

