# Claude audit: Exists-Subseq-Weakly-Tendsto-Prod

Auditor: claude (anthropic), 4 December 2026. Fingerprint 95df6d07891516e9663c6050b8a75f4445776d057f041d0f361bd46fb6d89053.

## Premises first (written before reading the Lean or the challenge)

No printed source; the note is tagged `project-lemma`. The standard statement it should express:
real Banach spaces $X$, $Y$, both reflexive; a sequence $(u_n) = (x_n, y_n)$ in $X \times Y$ that is
bounded (in any product norm, equivalently each component bounded). Conclusion: there are a strictly
increasing $\varphi : \mathbb N \to \mathbb N$ and $(x, y) \in X \times Y$ with $x_{\varphi(n)} \rightharpoonup x$
weakly in $X$ and $y_{\varphi(n)} \rightharpoonup y$ weakly in $Y$, i.e. $\ell(x_{\varphi(n)}) \to \ell(x)$ for every
$\ell \in X^*$ and likewise in $Y$. Proof: Eberlein–Šmulian/Kakutani in reflexive $X$ gives a weakly
convergent subsequence of $(x_n)$; extract a further one for $(y_n)$ along it (or apply it once in the
reflexive space $X \times Y$, whose dual is $X^* \times Y^*$). The witness is the subsequence and the limit;
nothing else.

## Source against note

No source; the Fidelity section says plainly that the note is a project lemma, and the front matter
carries the `project-lemma` tag, as section 7 of plan.md requires. The note's Statement matches the
premises above: reflexivity of $X$ and $Y$ as surjectivity of the canonical map into the double dual,
boundedness of the range, and one strictly increasing $\varphi$ with weak convergence of both
coordinates. The note states it for normed spaces without completeness; that loses nothing, since a
normed space isometric to its (complete) bidual is complete, so the hypotheses already make $X$, $Y$
Banach spaces.

## Note against Lean

The Lean statement, the challenge `Challenges.AnalysisBase.FunctionalAnalysis.WeakProduct` and the note
agree verbatim on binders, quantifiers and conclusion.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `X Y : Type*` | typing | carriers |
| `[NormedAddCommGroup X] [NormedSpace ℝ X]` | standing | real normed space; completeness follows from `hX` |
| `[NormedAddCommGroup Y] [NormedSpace ℝ Y]` | standing | as for `X` |
| `hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)` | source | reflexivity of $X$, the standard definition |
| `hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)` | source | reflexivity of $Y$ |
| `u : ℕ → X × Y` | source | the sequence |
| `hu : Bornology.IsBounded (Set.range u)` | source | boundedness in the product (sup) norm, equivalent to boundedness of both coordinates |
| conclusion `∃ x y φ, StrictMono φ ∧ …` | source | one subsequence, weak limits tested against all of `StrongDual ℝ X` and `StrongDual ℝ Y` |

For "source" read the premises above: the note is a project lemma, and those rows are the standard
mathematical hypotheses it is allowed to state.

**Witnesses.** $x$, $y$ and $\varphi$ depend on $u$ only, as they must; no constant appears.

**Proof sketch (project lemma).** $X$ and $Y$ are Banach by `hX`, `hY`. By Kakutani and
Eberlein–Šmulian, the bounded sequence $(u_{n,1})$ has a subsequence $u_{\psi(n),1} \rightharpoonup x$
in $X$. The sequence $(u_{\psi(n),2})$ is bounded in reflexive $Y$, so it has a subsequence along
$\chi$ with $u_{\psi(\chi(n)),2} \rightharpoonup y$. Then $\varphi = \psi \circ \chi$ is strictly
increasing, and weak convergence of $(u_{\varphi(n),1})$ to $x$ persists along the subsequence. The
statement is true.

**Vacuity.** The hypotheses are satisfiable: $X = Y = \mathbb R$ (finite dimensional, hence reflexive)
and $u \equiv 0$.

**Junk values.** None: no derivative, integral or division appears; weak convergence is written out
through `Tendsto` against every continuous functional, so there is no default value.

**Definitions.** Only Mathlib's `inclusionInDoubleDual`, `StrongDual`, `Bornology.IsBounded`,
`StrictMono`, `Tendsto`; they mean what the note says.

**Mechanical warnings.** `mfg.py coherence` prints no warning for this statement.

**Readability and weak targets.** Each hypothesis is standard mathematical language. This is the full
intended statement, not a stand-in.

**Known traps.** Not affected: reflexivity is assumed, so bounded sequences do have weakly convergent
subsequences (the $L^1$ trap does not arise).

Verdict: PASS
