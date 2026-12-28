# BOX-REFLECTION-CONTRACT report

Date: 2026-11-10
Agent: codex
Branch verified before reading the task: `work/BOX-REFLECTION-CONTRACT`.

## Delivered

Added the three requested theorem notes:

- `vault/AnalysisBase/Sobolev/Box-Even-Reflection.md` for
  `AnalysisBase.Sobolev.box_even_reflection`.
- `vault/AnalysisBase/Sobolev/Box-Odd-Reflection-C1.md` for
  `AnalysisBase.Sobolev.box_odd_reflection_c1`.
- `vault/AnalysisBase/Sobolev/Box-Higher-Order-Reflection-C1.md` for
  `AnalysisBase.Sobolev.box_higher_order_reflection_c1`.

Added `Challenges/AnalysisBase/Sobolev/BoxReflection.lean` and its `.json`
configuration. Each target has the same name, namespace, and verbatim signature
as its proved declaration, with `sorry` as its proof. The challenge imports only
Mathlib. The configuration names all three targets and the existing solution
module `AnalysisBase.Sobolev.BoxReflection`.

All three proposed headline results are proved in the module, so none was
omitted. Their signatures use only Mathlib definitions and inline expressions;
none requires an unavailable project definition, a definition move, or a new
definition note. The notes therefore require no project-definition links in
their Statements. Both source keys already exist in the canonical bibliography.

The notes contain JSON-valued front matter with `authored_by: ["codex"]`, no
`task` field, the four requested prose sections, and no generated sections.
No existing challenge, proof, `Spec/`, or `Interface/` file was changed.

## Source verification and discrepancies

The source passages were checked against text and page images in the primary
books, using the PDF skill in a read-only source review:

- [Brezis (2011)](<literature/books/foundations/Brezis2011.pdf>),
  §9.2, Lemma 9.2, printed p. 273, proof pp. 273–275, with the domain defined on
  p. 272. The lemma is on PDF page 288.
- [Evans (2010), second edition](<literature/books/foundations/Evans2010.pdf>),
  §5.4, Theorem 1, printed p. 268, proof steps 1–4 on pp. 268–270 (PDF pp. 283–285).
  The Sobolev norm convention was checked on printed p. 259.

The proposal contains three source-description errors, corrected in the notes
but left unchanged in the proposal and proof module because those files are
outside this packet:

1. Brezis's domain is a half-cylinder with a Euclidean ball as its tangential
   section, not the half-cube described in the proposal.
2. His proof of Lemma 9.2 uses cutoffs directly in the weak derivative identity;
   it does not use the proposal's asserted density reduction through Proposition 9.3.
3. Evans's reflection formula is in Step 2, equation (3), printed p. 269.
   Gluing is Step 3, pp. 269–270, and the estimate is Step 4, equation (7), p. 270.
   The relevant citation is therefore steps 1–4, not only Step 1 as in the
   proposal and the solution's attribution.

The notes distinguish the odd-reflection theorem from Brezis's actual even
reflection lemma. They also distinguish the local higher-order construction
from Evans's full bounded linear extension theorem, including its support
conclusion. Evans's finite-exponent Sobolev norm combines scalar derivative
norms in an ℓᵖ sum, whereas the final Lean bound uses their ordinary sum.

## Exact scope and boundary cases

- Both the input regularity and the even-reflection test-function regularity
  are ambient C¹ near each point of the respective closed boxes.
- Even reflection quantifies over every extended nonnegative exponent. For
  `0 < p < 1` the quantities are quasi-seminorms. At `p = 0`, Mathlib's
  `eLpNorm` is zero for the measurable restrictions here; the formal factor
  `2 ^ (1 / p.toReal)` equals one at both zero and infinity. The Statement
  gives these conventions explicitly rather than presenting an ordinary L⁰ norm.
- Odd reflection asserts C¹ regularity only on the open doubled box.
- Higher-order reflection asserts ambient C¹ near the closed doubled box and
  bounds the value, each scalar coordinate derivative, and their summed
  seminorm. It does not assert a vector-gradient norm bound or C² regularity.
- The higher-order theorem has no `a ≤ b` assumption. If ordering fails, both
  boxes are empty. All three results allow degenerate boxes. These cases are
  recorded rather than removed from the contract; no nondegenerate statement
  appeared false or vacuous. The regularity hypotheses prevent junk derivative
  values on the domains where the estimates apply.

## Validation

- `lake build Challenges.AnalysisBase.Sobolev.BoxReflection` succeeded.
  Warnings were the three intentional `sorry` declarations and Mathlib's module
  system advisory. Only this challenge module was requested, with no concurrent
  Lean build.
- A standard-library Python check confirmed verbatim signature equality with
  the solution, the exact target list and module names, Mathlib-only imports,
  the allowed axiom list, and Lean lines at most 100 columns.
- The same check parsed all front-matter values as JSON, checked the required
  fields and four sections, resolved the bibliography keys and note link, and
  checked that no generated sections were written.
- Independent read-only reviews checked the Statements against the signatures
  and the Fidelity sections against the books. These are drafting checks, not
  a recorded fidelity audit or human approval.

No `mfg.py check`, `mfg.py refresh`, bare `lake build`, library build, or record
generation command was run. Full landing gates and formal reviews remain for
the project workflow. No unresolved statement or source mismatch was found.
No repository content requested an unexpected action outside this packet.

## Commit and scope

Only the six permitted files were added. Staging them with `git add` failed with
`fatal: Unable to create .../.git/index.lock: Operation not permitted` (exit 128).
The sandbox makes `.git` read-only, so no commit could be created; all six files
are left uncommitted on `work/BOX-REFLECTION-CONTRACT`. Nothing was pushed or landed.
