# Fidelity comparison: Touching-By-C1-Function-Open

Auditor: codex. Date: 2026-12-07.

## Source reconstruction, written before opening the note or Lean

I read the author's local source in
`literature/books/Tran2021/chapter1-HJ.tex`.
Definition 1.7, lines 392–399, defines the Fréchet superdifferential by the
upper first-order error quotient at an interior point of an open subset of
finite-dimensional real Euclidean space. Theorem 1.8, lines 403–407,
assumes an arbitrary open set Ω ⊆ ℝⁿ and a continuous real-valued f on Ω.
For every x ∈ Ω and every p ∈ ℝⁿ, p ∈ D⁺f(x) if and only if there exists
φ ∈ C¹(Ω, ℝ) with Dφ(x) = p and f − φ having a local maximum at x.
The corresponding statement for D⁻ and a local minimum also holds.
There is no boundedness, compactness of Ω, Lipschitz bound, global
differentiability of f, or numerical bound on the touching function.
The existential test function may depend on Ω, f, x and p. Adding a
constant gives φ(x) = f(x), as the construction at lines 446–449 does.

The proof constructs a C¹ function in a ball and extends it smoothly
to Ω, lines 428–457. The later touching lemma at lines 736–752 assumes
continuous u and differentiability at an arbitrary x₀ ∈ Ω and produces
two C¹ tests with strict inequalities in a punctured ball and the same
derivative Du(x₀). It makes contact strict by adding or subtracting
|x − x₀|². Thus strict local contact at a prescribed jet does not require
any positive gap uniform in distance. Source misprints `u` for `f` in
Theorem 1.8's proof and `v` for `u` in the later lemma must be read in
their surrounding mathematical context; the misprint register records
them. These premises were written before reading the note, challenge,
or production declarations.

## Verdict and comparison

Verdict: PASS

The note faithfully states Lemma 1.15, with the explicitly disclosed and
valid strengthening to globally C¹ tests. Its two declarations include
both strict sides, equality of the values, and equality of the genuine
gradients. No source premise is replaced by a hidden assumption.

The note's citation `tranHamiltonJacobiEquationsTheory2021` exists in
`bibliography/mfgv10_nn.bib`; the statement and proof at source lines
736–752 are the claimed lemma. Misprint 2 of
`paper_registry/misprints/Tran2021.md` records `v` for `u`; the proof
at lines 744–751 confirms this reading, which the note discloses.
Theorem 1.8 is the source used in the proof, not a claim that the
differentiable-point theorem covers every possible superjet.

The note correctly distinguishes C¹(Ω) in the book from global C¹ in
Lean and continuity on Ω from whole-space continuity of u. Ambient
differentiability at an interior point is equivalent to differentiability
of the restriction, regardless of the values of u outside Ω. A
punctured ambient neighbourhood may be shrunk inside Ω. Thus the
conclusion is invariant under changing those outside values.

I read `lean/PDEBase/HamiltonJacobi/TouchingOpen.lean`, lines 42–101,
and `Challenges/PDEBase/HamiltonJacobi/TouchingOpen.lean`. A textual
comparison, normalizing whitespace only, found the two target signatures
identical between production and challenge. The first gives the upper
test alone; the second supplies both lower and upper tests, with their
correct inequality directions. Separate existential quantifiers in
the two conjuncts are equivalent to a joint pair of witnesses. The note
states the stronger, two-sided result accurately.

## Binder and hypothesis table

Rows shared by both declarations apply independently to each occurrence.
The conclusion's witnesses and local quantifiers are included too.
Neither theorem uses a project-defined bundle or structure in its
statement; there are consequently no unlisted bundle fields.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `n : ℕ` | standing | Source works in arbitrary finite-dimensional real Euclidean space ℝⁿ. |
| `Ω : Set (EuclideanSpace ℝ (Fin n))` | source | Arbitrary domain in Lemma 1.15. |
| `hΩ : IsOpen Ω` | source | Openness is explicit. |
| `u : EuclideanSpace ℝ (Fin n) → ℝ` | typing | Total representative of the source's function on Ω; only its restriction near x₀ is used. |
| `hu : ContinuousOn u Ω` | source | Source assumes u continuous on Ω, not globally. |
| `x₀ : EuclideanSpace ℝ (Fin n)` | source | Arbitrary point of differentiability. |
| `hx₀ : x₀ ∈ Ω` | source | Source explicitly puts x₀ in Ω. |
| `hd : DifferentiableAt ℝ u x₀` | source | Differentiability at this point, not C¹ regularity of u. |
| Upper witness `ψ : EuclideanSpace ℝ (Fin n) → ℝ`, in each theorem | source | The upper touching function, existentially quantified. |
| `ContDiff ℝ 1 ψ` on the whole space | ruled (plan.md, section 14, The setting) | Disclosed global extension in the same concrete Euclidean setting; justified by the cutoff argument below. |
| `ψ x₀ = u x₀` | source | Exact contact value. |
| `gradient ψ x₀ = gradient u x₀` | source | The source's equality of first derivatives, represented through Euclidean Riesz duality. |
| `x` in `∀ᶠ x in 𝓝[≠] x₀, u x < ψ x` | source | Every distinct point sufficiently close to x₀; this is precisely a punctured ball formulation. |
| Lower witness `φ : EuclideanSpace ℝ (Fin n) → ℝ`, in the second theorem | source | The lower touching function, existentially quantified independently of ψ. |
| `ContDiff ℝ 1 φ` on the whole space | ruled (plan.md, section 14, The setting) | Same disclosed extension and cutoff argument. |
| `φ x₀ = u x₀` | source | Exact lower contact value. |
| `gradient φ x₀ = gradient u x₀` | source | Same first derivative. |
| `x` in `∀ᶠ x in 𝓝[≠] x₀, φ x < u x` | source | Strict lower inequality on a punctured neighbourhood. |

The canonical real normed, inner product and finite-dimensional structures
on `EuclideanSpace ℝ (Fin n)` and the real codomain are typing data;
they add no assumed property of u. They also provide all the target-space
structure required for the Riesz representation of derivatives.

## Independent proof sketch and witness dependence

Differentiability at x₀ implies that Du(x₀) lies in both Fréchet
differentials. Apply Theorem 1.8 to obtain a C¹ upper contact g on Ω
with Dg(x₀) = Du(x₀). Choose a ball whose closure is contained in Ω
and a smooth cutoff χ supported inside that ball and equal to one on a
smaller ball at x₀. The function χg, extended by zero outside Ω, is
globally C¹: its support is compactly contained in Ω, so it vanishes
on a neighbourhood of every boundary point. It agrees with g near x₀.
Add the constant u(x₀) − g(x₀) and then |x − x₀|². The result is a
global C¹ upper test with exact contact, the same derivative, and a
strict upper inequality at every distinct sufficiently nearby point.
Apply the same construction to −u and negate for a lower test. This
both proves the global strengthening allowed by section 14 and shows
why no global extension of u, or boundary regularity of Ω, is needed.

Both witnesses and the implicit neighbourhood radii may depend on n,
Ω, u and x₀, and on harmless cutoff choices. The theorem asserts their
existence, not a canonical choice or a uniform quantitative estimate.
The same dependencies are allowed by Lemma 1.15. The conjunction gives
a common punctured neighbourhood by intersecting the two neighbourhoods.

## Definitions, vacuity and known traps

Although this is a theorem audit, the definitions controlling its meaning
were checked separately. Body: PASS — `gradient` is Mathlib's
`(toDual ℝ _).symm (fderiv ℝ _ _)`, and `ContDiff ℝ 1` is C¹, not
analytic or merely pointwise differentiable. Carrier/type: PASS —
finite-dimensional Euclidean real functions, with the real inner product,
are exactly the source's setting. Representative independence: PASS —
there is no quotient of functions; changing u off Ω leaves all local
data at x₀ unchanged. Characterization: PASS — the filter
`𝓝[≠] x₀` expresses strict inequality on a punctured neighbourhood,
and the equalities at x₀ prevent a detached or approximate contact.
Arbitrary-choice dependence: PASS — the gradient is unique under the
stated differentiability assumptions; the existential tests may be
nonunique without making the statement depend on an arbitrary value.

The zero derivative fallback is excluded by `hd` for u and global C¹
for both tests. No integral, division, supremum fallback, or unguarded
choice appears in either target's statement. The imported touching
theorem is used as a proved lemma, not assumed as a hypothesis.

For a concrete nonvacuity check, take n = 1, Ω = ℝ, x₀ = 0,
u(x) = x², φ(x) = 0 and ψ(x) = 2x². All hypotheses hold, the
gradients agree at 0, and both strict inequalities hold for x ≠ 0.
An empty Ω cannot satisfy `hx₀`; the theorem does not claim an interior
point exists in an empty set. In dimension zero the punctured filter is
empty, and strictness is harmlessly vacuous on the one-point space,
while equality and the unique derivative still hold. Positive dimensions
have the intended substantive content.

Readability: every hypothesis has the standard meaning in the source.
Weak targets: the second theorem is the full two-sided Lemma 1.15 on
the stated domain, with the first retained as its useful one-sided part.
The compact-support trap does not occur in the target; the proof sketch's
cutoff explicitly has support contained in Ω. There is no L∞ duality,
L¹ weak compactness, integration, or vector-valued codomain issue.

## Mechanical warnings and validation

The parent auditor checked that the existing export is current by
comparing `project.input_hash` with `.lake/build/lean4mfg/inputs.sha`,
then ran the read-only `mfg.check_coherence(root, False)` implementation
used by the CLI. No warning or problem names this note or its statements;
`coherence.disguised_theorems` on the audited set returns an empty list.
In particular there is no argument-free Prop definition masquerading
as a hypothesis. The two requested declarations are present in the
export. The whole-tree coherence command nevertheless exits 1 because
`docs/ledger.csv` is out of date, and reports the unrelated generic
backlog of 426 upstream declarations lacking notes. This comparison
does not claim the global coherence gate passed, and no ledger or
other record was changed.

Required form check: `python3 'tools/mfg.py' audit-form reviews/Touching-By-C1-Function-Open.codex.comparison.md`
reports `the form is right (PASS)`.
