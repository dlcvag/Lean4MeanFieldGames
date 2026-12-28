# GomesUcer2026: from Borel to Lebesgue measurability of the Hamiltonian

Written on 30 November 2026, and carried out the same day: see "What was done" at the end. It closes the finding `GU-BOREL-H` in `paper_registry/GomesUcer2026.toml`.

## The gap

Problem 1 of the paper (line 206 of `main.tex`) asks that $H$ be measurable, read as Lebesgue measurable on the cylinder $Q$. The challenge's `ProblemSetting.measurable_H` asks for joint **Borel** measurability of $(z,p,m)\mapsto H(z,p,m)$ on all of space-time $\times\ \mathbb{R}^d\times[0,\infty)$. So the four main theorems cover fewer Hamiltonians than the paper's. The finding's example is $H=p^2-m+1_N(t)$, with $N$ a non-Borel subset of a Lebesgue-null set. The owner accepted the restriction on 24 November 2026 as a stopgap. The proof uses joint Borel measurability in the countable dense reduction for Assumption 6.

## The idea: reduce, don't re-prove

The 31,700-line proof stays as it is.

The paper's $H$ is Carathéodory: measurable in $z$, and continuous in $(p,m)$ on $\{m\ge0\}$ for almost every $z$. Such an $H$ has a jointly Borel version $\tilde H$ with $\tilde H(z,\cdot,\cdot)=H(z,\cdot,\cdot)$ for every $z$ outside one Lebesgue-null set. In the same way, $D_pH$ has a version $\widetilde{D_pH}$ that is the momentum derivative of $\tilde H$ off a null set.

Every condition the challenge places on $H$ and $D_pH$ holds at almost every $z$. That includes the nested almost-everywhere statements in Assumptions 3–6 (`HypothesisNoTimeSpaceHighOrder`, `HypothesisHighestOrderFree` and `HypothesisJointHighOrderFree`), and the integrals in the solution predicates and the VI. A product of null sections is null. The one exception is `periodic_H`, which holds at every point; the construction keeps it (step 1). So each hypothesis and each solution predicate is unchanged when $H$ is replaced by $\tilde H$. The Borel theorems then apply to $\tilde H$, and their conclusions transfer back to $H$.

## Steps

1. **Borel version of a Carathéodory function.** This is a library lemma, reusable, for `lean/AnalysisBase/`: a σ-finite measure space $(X,\mu)$, a separable metric space $S$, and $f:X\times S\to\mathbb{R}$ such that every section $x\mapsto f(x,s)$ is $\mu$-a.e. measurable and $f(x,\cdot)$ is continuous for $\mu$-a.e. $x$. Then there are a measurable null set $N$ and a jointly measurable $g$ with $g(x,\cdot)=f(x,\cdot)$ for $x\notin N$.

   Proof: choose a countable dense $D\subseteq S$ and measurable versions of the sections at $D$. Collect their exceptional sets and the discontinuity set into one measurable null $N$. Off $N$, $g(x,\cdot)$ is the continuous extension from $D$, and $g = 0$ on $N$. A function measurable in $x$ and continuous in $s$ is jointly measurable, which the library has in Carathéodory form (see [[Caratheodory-Infimum-Measurable]] and Scorza-Dragoni, which is a fallback).

   **Periodic variant:** for $H$ periodic in space, set $\tilde H(t,x,\cdot)=g(t,\{x\},\cdot)$, using the fractional part. The set $\{(t,x):(t,\{x\})\in N\}$ is a countable union of integer translates of a null set, so it is null.
2. **Transfer lemmas.** These go in the paper's package, next to the proof. If $H=\tilde H$ and $D_pH=\widetilde{D_pH}$ for every $(p,m)$ with $m\ge0$, at almost every $z$ in the cylinder, then each of the following holds for one exactly when it holds for the other:
   - `ProblemSetting`, apart from `measurable_H`;
   - `HypothesisMonotone`, `HypothesisSemiStrictMonotone`, `HypothesisPowerGrowth` (whose data $C,V$ carry over), `HypothesisNoDensityHighOrder`, `HypothesisNoTimeSpaceHighOrder`, `HypothesisHighestOrderFree`, `HypothesisJointHighOrderFree` and the Lagrangian lower bound;
   - `HJUpperIntegrability`, `IsMFGSolution`, the VI solution predicate, `IsRegularMFGPair`, `ValueClassU` and `SubsolutionClassS`.

   The assumptions that depend on `hpow` take the transported `hpow`. About fifteen lemmas, each short. If any field turns out to hold at every $z$ rather than almost every $z$, stop and report it, because the reduction then needs that field changed.
3. **The challenge change.** In `ProblemSetting`, replace `measurable_H` by Lebesgue measurability. Recommended form: every section $z\mapsto H(z,p,m)$ with $m\ge0$ is a.e. measurable for the cylinder measure (`AEMeasurable … (cylMeasure T d)`). With the existing a.e. continuity in $(p,m)$, this is the Carathéodory condition. It is implied by both readings of the paper's "measurable": a jointly Lebesgue measurable $H$ that is continuous in $(p,m)$ has measurable sections, by Fubini at almost every point of a dense set and then by continuity. Log the change in `docs/SPEC_CHANGES.md`, and change `Spec/` identically, since the challenge stands alone.
4. **Wrappers for the four theorems.** Each one builds $\tilde H$ and $\widetilde{D_pH}$ by step 1, transfers the hypotheses by step 2, applies the existing Borel theorem, and transfers the conclusion back. The existing theorems become private Borel lemmas.
5. **Notes and records.**
   - Update the Statement of GU-Problem-Setting.
   - Remove the Borel paragraph from the Fidelity sections of the four theorem notes.
   - Mark `GU-BOREL-H` resolved in the registry, saying how.
   - Add the new library lemma's note.
   - The fingerprints of GU-Problem-Setting and the four theorem notes change, so each needs fresh Codex and Antigravity audits. The library lemma's note needs the panel of its non-authoring families.
6. **Land, and refresh the Palomar export** of the paper if one exists.

## Size and delegation

A few hundred to about 1,500 lines of Lean. Step 1 is the only real analysis. Step 2 is mechanical, though there are many lemmas. Step 4 is short. Hand steps 1–4 to one strong model at high effort, as one packet on a branch cut from `main` after `land/gu` has landed, so that the landing isn't disturbed. Builds go through the slot as usual.

## Decision for the owner

The form of the new hypothesis. The recommended form, a.e. measurable sections, is the weakest. It covers both readings of the paper. A literal alternative is joint measurability for the completed product measure on $Q\times\mathbb{R}^d\times[0,\infty)$. It is closer to the word "measurable", but stronger as a hypothesis, and so gives a weaker theorem.

**Decided on 30 November 2026.** The owner chose the recommended form, almost-everywhere measurable sections: for every `p` and every `m ≥ 0`, `z ↦ H z p m` is `AEMeasurable … (cylMeasure T d)`, replacing `ProblemSetting.measurable_H`. The owner also asked for the short lemma that a jointly measurable `H` for the completed product measure, continuous in `(p, m)` for almost every `z`, has such sections, so that GU-Problem-Setting can say both readings are covered.

## What was done

Carried out on 30 November 2026, on branch `claude/gu-lebesgue-ed823c`. It turned out simpler than steps 2 and 4 expected. The proof used joint measurability of `H` in exactly two places, `Data.ofChallenge` (`BridgeData.lean`), whose `Data.measurable_H` asks only for almost-everywhere strong measurability on a product, and `integrable_chalH_zero` (`BridgeConvHJ.lean`), and both are almost-everywhere statements. The field `periodic_H` is never used by the proof. So `H` is never replaced by $\tilde H$: those two proofs take the jointly Borel version from step 1 (`Papers.GomesUcer2026.exists_measurable_version_H`, in `BridgeMeasurable.lean`), and nothing else changes. No transfer lemmas, wrappers or periodic variant are needed, and the four theorems keep their proofs.

- Step 1: `AnalysisBase.Lp.exists_measurable_ae_eq_of_caratheodory` and, for the converse, `AnalysisBase.Lp.aemeasurable_section_of_aemeasurable_prod`, in `lean/AnalysisBase/Lp/CaratheodoryVersion.lean`, with notes Caratheodory-Measurable-Version and Caratheodory-AE-Sections-Of-Product and one challenge.
- Step 3: the challenge and `Spec/` change, logged in `docs/SPEC_CHANGES.md`.
- Step 5: the notes and the registry. Fingerprints change for GU-Problem-Setting and the four theorem notes; all of them, and the two new library notes, need fresh audits.
