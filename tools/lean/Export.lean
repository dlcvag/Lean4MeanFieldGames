/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Lean

/-!
# Export declarations for the notes, the fingerprints and the coherence check

`lake exe lean4mfg_export [--legacy] <names-file> <module>...` imports the modules and prints one
JSON array per line, so that neither it nor its reader ever holds the whole output:

* `["data", name, text]`: the exact data of one project declaration that a requested statement
  reaches, printed once however many statements reach it, and before the first that does. A term
  appears in it as its digest, `sha256:` and 64 hexadecimal digits (see `Export.digest`);
* `["requested", name, record]`: for each name in the file that exists, its kind, module, source
  lines, signature, exact statement,
  and meaning: the statement dependencies inside the project, the project's declarations they
  reach (whose exact data is in their `data` lines, each marked `prop` if its type is `Prop`
  itself), and the names where traversal stopped at the project's boundary;
  `upstream` lists the names outside the project that a reader would cite in the statement itself,
  with their modules: public declarations of Mathlib, TauCeti and the packages they
  use, but not of Lean's core (`Init`, `Std`, `Lean`), not instances or projections, and not those
  only in instance arguments. Each needs a note (plan.md, section
  14, "Upstream results in the vault and book"). For the proof, which a note's written proof
  follows: `proof_uses`, the constants it uses directly; `proof_helpers`, the project's
  declarations with no note that it reaches, through their proofs and values; `proof_reaches`, the
  requested declarations, the project's or upstream, it reaches directly or through those;
  `proof_upstream`, the named constants outside the project and without notes that it and those
  helpers use directly, instances included and marked, with their modules and kinds: what a
  written proof may cite as standard results; and
  `proof_digest`, a digest of the proof and of the helpers' bodies; and `helper_uses`, the
  helpers it uses directly, looking through the declarations Lean generates for it;
* `["helper", name, record]`: for each helper some requested declaration reaches, after the last
  `requested` line, its kind, module, source lines and signature, and the same `proof_` fields and
  `helper_uses` as a requested record, so that a lemma written once for a helper can be checked
  against its own proof;
* `["project", record]`: each public declaration defined in the project's modules;
* `["end"]`, last, so that a reader can tell a complete export from one cut short.

`mfg.py`'s `read_export` puts these back together into one record per requested name, as earlier
versions of this program printed it whole.

Traversal stops at the project's boundary because the Mathlib pin fixes everything beyond it.

With `--legacy` as the first argument, a term is printed as the text of Lean's `repr`, as it was
before 2 December 2026. That text writes a shared subterm out again each time it occurs, so one
statement can take hundreds of megabytes. It is kept only so that `mfg.py migrate-fingerprints` can
find the fingerprint an approval was recorded under.
-/

open Lean

namespace Export

/-- Is `mod` one of the project's modules? -/
def inProject (mod : Name) : Bool :=
  [`AnalysisBase, `PDEBase, `NumericsBase, `MFG, `Papers, `Challenges].any (·.isPrefixOf mod)

/-- The module defining `c`, if it's imported. `names` is `env.header.moduleNames`, passed in
because that rebuilds an array of every imported module on each use, which over all of Mathlib's
constants took most of the exporter's time. -/
def moduleOf? (env : Environment) (names : Array Name) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => names[i.toNat]!

/-- A short name for the kind of a declaration. -/
def kindOf (env : Environment) (c : ConstantInfo) : String :=
  if isStructure env c.name then "structure"
  else match c with
    | .thmInfo _ => "theorem"
    | .defnInfo _ | .opaqueInfo _ => "def"
    | .inductInfo _ => "inductive"
    | .axiomInfo _ => "axiom"
    | _ => "other"

/-- Remove what doesn't affect meaning: binder names and metadata. Binder names must go, because
the elaborator puts the module's name into generated ones, such as an unnamed instance argument's.
A challenge and its solution would otherwise differ. Binder annotations are kept. -/
partial def canonical : Expr → Expr
  | .forallE _ t b i => .forallE `x (canonical t) (canonical b) i
  | .lam _ t b i => .lam `x (canonical t) (canonical b) i
  | .letE _ t v b d => .letE `x (canonical t) (canonical v) (canonical b) d
  | .mdata _ e => canonical e
  | .app f a => .app (canonical f) (canonical a)
  | .proj n i e => .proj n i (canonical e)
  | e => e

/-! ### SHA-256

Written out here because the exporter may import only Lean's core, which has no cryptographic hash.
`lean4mfg_export --self-test` checks it against the standard test vectors. -/

namespace Sha256

/-- The round constants. -/
def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial hash value. -/
def H0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@[inline] def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- Process the 64-byte block of `m` that starts at `off`. -/
def compress (h : Array UInt32) (m : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [0:16] do
    let j := off + 4 * i
    w := w.push ((m[j]!.toUInt32 <<< 24) ||| (m[j + 1]!.toUInt32 <<< 16) |||
      (m[j + 2]!.toUInt32 <<< 8) ||| m[j + 3]!.toUInt32)
  for i in [16:64] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for i in [0:64] do
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
    let t1 := hh + s1 + ch + K[i]! + w[i]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + maj
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

/-- The SHA-256 hash of `msg`, as 32 bytes. -/
def hash (msg : ByteArray) : ByteArray := Id.run do
  let bits : UInt64 := msg.size.toUInt64 * 8
  let mut m := msg.push 0x80
  while m.size % 64 != 56 do
    m := m.push 0
  for i in [0:8] do
    m := m.push (bits >>> (8 * (7 - i)).toUInt64).toUInt8
  let mut h := H0
  for i in [0:m.size / 64] do
    h := compress h m (64 * i)
  let mut out := ByteArray.emptyWithCapacity 32
  for x in h do
    out := (((out.push (x >>> 24).toUInt8).push (x >>> 16).toUInt8).push (x >>> 8).toUInt8).push
      x.toUInt8
  return out

/-- Lower-case hexadecimal. -/
def hex (b : ByteArray) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut s := ""
  for x in b do
    s := (s.push digits[(x >>> 4).toNat]!).push digits[(x &&& 15).toNat]!
  return s

end Sha256

/-! ### The digest of a term

A term's digest is the SHA-256 hash of its head and of its parts' digests, so that equal terms have
equal digests and different terms have different ones, unless SHA-256 collides. What doesn't affect
meaning is left out, as `canonical` leaves it out: binder names and metadata. A subterm that occurs
many times is hashed once, since its digest is remembered by the address of the object that holds
it. Lean's `repr`, used before, wrote such a subterm out again each time, and one statement about a
Sobolev space came to 536 MB of text. -/

/-- Digests already computed, by the address of the term's object. An address names one object for
as long as the object lives, and the environment keeps every term reached from it alive. -/
abbrev Memo := Std.HashMap USize ByteArray

/-- Append a number as eight bytes. -/
def pushNat (b : ByteArray) (n : Nat) : ByteArray := Id.run do
  let x := n.toUInt64
  let mut b := b
  for i in [0:8] do
    b := b.push (x >>> (8 * (7 - i)).toUInt64).toUInt8
  return b

/-- Append a string, with its length first, so that no two lists of strings give the same bytes. -/
def pushStr (b : ByteArray) (s : String) : ByteArray :=
  let u := s.toUTF8
  (pushNat b u.size) ++ u

/-- Append a universe level. -/
partial def pushLevel (b : ByteArray) : Level → ByteArray
  | .zero => b.push 0
  | .succ u => pushLevel (b.push 1) u
  | .max u v => pushLevel (pushLevel (b.push 2) u) v
  | .imax u v => pushLevel (pushLevel (b.push 3) u) v
  | .param n => pushStr (b.push 4) n.toString
  | .mvar n => pushStr (b.push 5) n.name.toString

def binderByte : BinderInfo → UInt8
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

/-- The digest of a term, as 32 bytes. Each kind of term starts with its own byte. -/
unsafe def digestBytes (e : Expr) : StateM Memo ByteArray := do
  if let .mdata _ b := e then return ← digestBytes b
  let key := ptrAddrUnsafe e
  if let some d := (← get)[key]? then return d
  let head : ByteArray := ByteArray.emptyWithCapacity 128
  let bytes ← match e with
    | .bvar i => pure (pushNat (head.push 1) i)
    | .fvar id => pure (pushStr (head.push 2) id.name.toString)
    | .mvar id => pure (pushStr (head.push 3) id.name.toString)
    | .sort u => pure (pushLevel (head.push 4) u)
    | .const n us =>
      pure (us.foldl pushLevel (pushNat (pushStr (head.push 5) n.toString) us.length))
    | .app f a => do
      let df ← digestBytes f
      let da ← digestBytes a
      pure (head.push 6 ++ df ++ da)
    | .lam _ t b i => do
      let dt ← digestBytes t
      let db ← digestBytes b
      pure ((head.push 7).push (binderByte i) ++ dt ++ db)
    | .forallE _ t b i => do
      let dt ← digestBytes t
      let db ← digestBytes b
      pure ((head.push 8).push (binderByte i) ++ dt ++ db)
    | .letE _ t v b nondep => do
      let dt ← digestBytes t
      let dv ← digestBytes v
      let db ← digestBytes b
      pure ((head.push 9).push (if nondep then 1 else 0) ++ dt ++ dv ++ db)
    | .lit (.natVal n) => pure (pushStr (head.push 10) (toString n))
    | .lit (.strVal s) => pure (pushStr (head.push 11) s)
    | .proj s i e => do
      let de ← digestBytes e
      pure (pushNat (pushStr (head.push 12) s.toString) i ++ de)
    | .mdata _ _ => pure head
  let d := Sha256.hash bytes
  modify (·.insert key d)
  return d

/-- How terms are written: as digests, or, for `--legacy`, as the text of `repr`. -/
structure Writer where
  legacy : Bool
  memo : IO.Ref Memo

/-- An exact, unambiguous form of a term, up to what doesn't affect meaning. -/
unsafe def Writer.exact (w : Writer) (e : Expr) : IO String := do
  if w.legacy then return (repr (canonical e)).pretty 1000000
  let memo ← w.memo.modifyGet fun m => (m, {})  -- Taken out, so that it is updated in place.
  let (d, memo) := (digestBytes e).run memo
  w.memo.set memo
  return "sha256:" ++ Sha256.hex d

/-- Constants that the meaning of `info` depends on. -/
def meaningDeps : ConstantInfo → Array Name
  | .defnInfo a => a.type.getUsedConstants ++ a.value.getUsedConstants
  | .opaqueInfo a => a.type.getUsedConstants ++ a.value.getUsedConstants
  | .inductInfo a => a.type.getUsedConstants ++ a.ctors.toArray
  | info => info.type.getUsedConstants

/-- The exact data of one project declaration. A theorem contributes only its statement. -/
unsafe def exactData (w : Writer) : ConstantInfo → IO String
  | .defnInfo a => return s!"def {a.levelParams} {← w.exact a.type} := {← w.exact a.value}"
  | .opaqueInfo a => return s!"opaque {a.levelParams} {← w.exact a.type} := {← w.exact a.value}"
  | info => return s!"{info.levelParams} {← w.exact info.type}"

/-- Is this a proposition with no arguments, that is, is its type `Prop` itself? Assuming or
concluding one is assuming or proving a fixed claim, which the coherence check warns of. -/
def isPropConstant (info : ConstantInfo) : Bool :=
  match canonical info.type with
  | .sort .zero => true
  | _ => false

/-- Project constants reached from `c`, and the names where traversal stopped at the boundary. -/
partial def closure (env : Environment) (names : Array Name) (c : Name) :
    StateM (NameSet × Array Name × NameSet) Unit := do
  if (← get).1.contains c then return
  modify fun (s, l, b) => (s.insert c, l, b)
  let some info := env.find? c | return
  let isLocal := (moduleOf? env names c).any inProject
  unless isLocal do
    modify fun (s, l, b) => (s, l, b.insert c)
    return
  modify fun (s, l, b) => (s, l.push c, b)
  for n in meaningDeps info do closure env names n

/-- Is this a declaration a person wrote and would cite, rather than generated machinery? -/
def isPublic (env : Environment) (c : ConstantInfo) : Bool :=
  !c.name.isInternal && !isPrivateName c.name && !isAuxRecursor env c.name &&
    !isNoConfusion env c.name && !Meta.isInstanceCore env c.name &&
    !(env.isProjectionFn c.name) &&
    match c with
    | .ctorInfo _ | .recInfo _ | .quotInfo _ => false
    | _ => true

/-- Is `c`, declared in module `m` outside the project, one a reader of the book would cite? -/
def isUpstreamCited (env : Environment) (m : Name) (c : ConstantInfo) : Bool :=
  !([`Init, `Std, `Lean].any (·.isPrefixOf m)) && isPublic env c

/-- The constants a reader sees in a statement: those of its explicit and implicit binders and its
conclusion. Instance arguments, such as `[IsScalarTower 𝕜 E F]`, are skipped, since they're
machinery the reader takes for granted. -/
partial def readerConstants : Expr → NameSet
  | .forallE _ ty body bi =>
    let rest := readerConstants body
    if bi.isInstImplicit then rest
    else ty.getUsedConstants.foldl (fun (s : NameSet) n => s.insert n) rest
  | e => e.getUsedConstants.foldl (fun (s : NameSet) n => s.insert n) {}

/-- The constants a theorem's proof uses directly, by name. -/
def proofUses : ConstantInfo → List String
  | .thmInfo t => t.value.getUsedConstants.toList.eraseDups.map fun n : Name => n.toString
  | _ => []

/-- What a proof reaches through the project's declarations that have no note: those declarations,
its helpers, and the requested declarations, which have notes, where it stops, whether they are
the project's or upstream ones. Traversal also stops at the project's boundary: the theorems of Mathlib a proof uses number in the hundreds, most
of them steps no reader would cite, so a written proof names the standard results it rests on. -/
structure ProofReach where
  helpers : NameSet := {}
  noted : NameSet := {}
  /-- The constants outside the project, and without notes, that the body and the helpers use
  directly: what a written proof may cite as a standard result. -/
  upstream : NameSet := {}
  deriving Inhabited

/-- The body a proof goes through: a theorem's proof or a definition's value. -/
def bodyOf? : ConstantInfo → Option Expr
  | .thmInfo t => some t.value
  | .defnInfo d => some d.value
  | .opaqueInfo o => some o.value
  | _ => none

/-- Is this helper one a reader would be shown as a lemma: written by a person, possibly private,
and not a constructor, recursor, projection or other generated declaration? -/
def isListedHelper (env : Environment) (c : ConstantInfo) : Bool :=
  !((privateToUserName? c.name).getD c.name).isInternal && !isAuxRecursor env c.name &&
    !isNoConfusion env c.name && !(env.isProjectionFn c.name) &&
    match c with
    | .ctorInfo _ | .recInfo _ | .quotInfo _ => false
    | _ => true

/-- What the body of `c` reaches, memoized, since helpers are shared. `requested` are the names
with notes, where traversal stops. -/
partial def proofReach (env : Environment) (names : Array Name) (requested : NameSet) (c : Name) :
    StateM (NameMap ProofReach) ProofReach := do
  if let some r := (← get).find? c then return r
  let mut r : ProofReach := {}
  if let some body := (env.find? c).bind bodyOf? then
    for u in body.getUsedConstants do
      if u == c then continue
      let some info := env.find? u | continue
      match moduleOf? env names u with
      | some m =>
        -- A declaration with a note is where the proof stops, inside the project or not: an
        -- upstream theorem with a note of its own is cited as one of the book's results.
        if requested.contains u then
          r := { r with noted := r.noted.insert u }
        else if !inProject m then
          if isListedHelper env info then r := { r with upstream := r.upstream.insert u }
        else
          if isListedHelper env info then r := { r with helpers := r.helpers.insert u }
          let s ← proofReach env names requested u
          r := { helpers := s.helpers.toList.foldl (·.insert ·) r.helpers,
                 noted := s.noted.toList.foldl (·.insert ·) r.noted,
                 upstream := s.upstream.toList.foldl (·.insert ·) r.upstream }
      | none => pure ()
  modify (·.insert c r)
  return r

/-- The helpers the body of `c` uses directly: the listed helpers among the project's constants it
uses, looking through the declarations Lean generates, such as auxiliary lemmas and matchers, and
stopping at the requested names, which have notes. Memoized, and safe on a cycle. -/
partial def helperUses (env : Environment) (names : Array Name) (requested : NameSet) (c : Name) :
    StateM (NameMap NameSet) NameSet := do
  if let some r := (← get).find? c then return r
  modify (·.insert c {})
  let mut r : NameSet := {}
  if let some body := (env.find? c).bind bodyOf? then
    for u in body.getUsedConstants do
      if u == c || requested.contains u then continue
      let some info := env.find? u | continue
      let some m := moduleOf? env names u | continue
      unless inProject m do continue
      if isListedHelper env info then
        r := r.insert u
      else
        let s ← helperUses env names requested u
        r := s.toList.foldl (·.insert ·) r
  modify (·.insert c r)
  return r

/-- A digest of a theorem's proof and of each helper's body, in the order of their names, so that a
proof written out in prose can be seen to be out of date. Empty for a definition, and under
`--legacy`. -/
unsafe def proofDigest (w : Writer) (c : ConstantInfo) (reach : ProofReach) : MetaM String := do
  if w.legacy || !(c matches .thmInfo _) then return ""
  let env ← getEnv
  let mut text := ""
  for n in #[c.name] ++ (reach.helpers.toList.toArray.qsort Name.lt) do
    if let some body := (env.find? n).bind bodyOf? then
      text := text ++ n.toString ++ " " ++ (← w.exact body) ++ "\n"
  return "sha256:" ++ Sha256.hex (Sha256.hash text.toUTF8)

/-- A digest of a helper's body and of each helper it reaches, as `proofDigest` for a theorem, but
for a helper of any kind, since a lemma written for a definition is out of date when its value
changes. Empty under `--legacy`. -/
unsafe def helperDigest (w : Writer) (c : ConstantInfo) (reach : ProofReach) : MetaM String := do
  if w.legacy then return ""
  let env ← getEnv
  let mut text := ""
  for n in #[c.name] ++ (reach.helpers.toList.toArray.qsort Name.lt) do
    if let some body := (env.find? n).bind bodyOf? then
      text := text ++ n.toString ++ " " ++ (← w.exact body) ++ "\n"
  return "sha256:" ++ Sha256.hex (Sha256.hash text.toUTF8)

/-- The fields of what a proof reaches, which requested and helper records share. -/
def reachFields (env : Environment) (reach : ProofReach) (uses : NameSet) : List (String × Json) :=
  let names := env.header.moduleNames
  [("helper_uses", toJson ((uses.toList.toArray.qsort Name.lt).toList.map (·.toString))),
   ("proof_helpers", toJson (reach.helpers.toList.map (·.toString))),
   ("proof_reaches", toJson (reach.noted.toList.map (·.toString))),
   ("proof_upstream", Json.arr (reach.upstream.toList.toArray.filterMap fun n => do
      let info ← env.find? n
      let m ← moduleOf? env names n
      return Json.mkObj [("name", n.toString), ("module", m.toString),
        ("kind", kindOf env info), ("instance", toJson (Meta.isInstanceCore env n))]))]

/-- The JSON record of one helper: what a lemma written for it is checked against. -/
unsafe def helperEntry (w : Writer) (c : ConstantInfo) (reach : ProofReach) (uses : NameSet) :
    MetaM Json := do
  let env ← getEnv
  let sig ← PrettyPrinter.ppSignature c.name
  let range ← findDeclarationRanges? c.name
  return Json.mkObj (([
    ("kind", kindOf env c),
    ("range", match range with
      | some r => Json.mkObj [("line", r.range.pos.line), ("end_line", r.range.endPos.line)]
      | none => Json.null),
    ("module", ((moduleOf? env env.header.moduleNames c.name).map (·.toString)).getD ""),
    ("signature", sig.fmt.pretty 100)] : List (String × Json)) ++ reachFields env reach uses ++
    [("proof_digest", toJson (← helperDigest w c reach))])

/-- The JSON record for one requested declaration, and the project declarations it reaches, whose
exact data the caller prints. -/
unsafe def entry (w : Writer) (c : ConstantInfo) (reach : ProofReach) (uses : NameSet) :
    MetaM (Json × Array Name) := do
  let env ← getEnv
  let names := env.header.moduleNames
  let sig ← PrettyPrinter.ppSignature c.name
  let ((), (_, localData, boundary)) := (closure env names c.name).run ({}, #[], {})
  -- A definition's meaning is its body, so a reader of its note sees what the body uses too.
  let readerSet := match c with
    | .defnInfo d => d.value.getUsedConstants.foldl (fun (s : NameSet) n => s.insert n)
        (readerConstants c.type)
    | _ => readerConstants c.type
  let statementDeps := c.type.getUsedConstants.filter fun n =>
    n != c.name && (moduleOf? env names n).any inProject
  -- Where it is in its source file, so a reader can be shown a definition's body as written.
  let range ← findDeclarationRanges? c.name
  let statement ← w.exact c.type
  return (Json.mkObj (([
    ("kind", kindOf env c),
    ("range", match range with
      | some r => Json.mkObj [("line", r.range.pos.line), ("end_line", r.range.endPos.line)]
      | none => Json.null),
    ("module", ((moduleOf? env names c.name).map (·.toString)).getD ""),
    ("signature", sig.fmt.pretty 100),
    ("level_params", toJson (c.levelParams.map (·.toString))),
    ("statement", statement),
    ("statement_deps", toJson (statementDeps.map (·.toString)).toList.eraseDups),
    ("local_closure", Json.arr (localData.map fun n =>
      Json.mkObj [("name", n.toString),
        ("kind", ((env.find? n).map (kindOf env)).getD ""),
        ("internal", toJson n.isInternal),
        ("prop", toJson (((env.find? n).map isPropConstant).getD false))])),
    ("boundary", toJson (boundary.toList.map (·.toString))),
    ("upstream", Json.arr (readerSet.toList.toArray.filterMap fun n => do
      let m ← moduleOf? env names n
      let info ← env.find? n
      guard (!inProject m && isUpstreamCited env m info)
      return Json.mkObj [("name", n.toString), ("module", m.toString),
        ("kind", kindOf env info), ("instance", toJson (Meta.isInstanceCore env n))])),
    ("proof_uses", toJson (proofUses c))] : List (String × Json)) ++ reachFields env reach uses ++
    [("proof_digest", toJson (← proofDigest w c reach))]), localData)

end Export

open Export in
unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--self-test"] then
    -- The standard test vectors: the empty message, "abc", and one of 56 bytes, which needs a
    -- second block for its padding.
    let cases := [
      ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
      ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
      ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")]
    for (text, expected) in cases do
      let got := Sha256.hex (Sha256.hash text.toUTF8)
      if got != expected then
        IO.eprintln s!"SHA-256 of {repr text} is {got}, not {expected}"; return 1
    IO.println "sha256: ok"
    return 0
  let (legacy, args) := match args with
    | "--legacy" :: rest => (true, rest)
    | _ => (false, args)
  let namesFile :: mods := args
    | IO.eprintln "usage: lean4mfg_export [--legacy] <names-file> <module>..."; return 2
  let w : Writer := { legacy, memo := ← IO.mkRef {} }
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let names := (← IO.FS.lines namesFile).filter (!·.isEmpty) |>.map String.toName
  let imports := mods.toArray.map fun m => ({ module := m.toName } : Import)
  let env ← importModules imports {} (trustLevel := 0) (loadExts := true)
  let out ← IO.getStdout
  let line (fields : Array Json) : IO Unit := out.putStrLn (Json.arr fields).compress
  let run : MetaM Unit := do
    let env ← getEnv
    let mut printed : NameSet := {}
    let requested := names.foldl (fun (s : NameSet) n => s.insert n) {}
    let mut reaches : NameMap ProofReach := {}
    let mut usesMemo : NameMap NameSet := {}
    let mut helpers : NameSet := {}
    for n in names do
      if let some c := env.find? n then
        let (reach, memo) := (proofReach env env.header.moduleNames requested n).run reaches
        reaches := memo
        let (uses, umemo) := (helperUses env env.header.moduleNames requested n).run usesMemo
        usesMemo := umemo
        helpers := reach.helpers.toList.foldl (·.insert ·) helpers
        let (record, reached) ← entry w c reach uses
        for d in reached do
          if !printed.contains d then
            printed := printed.insert d
            if let some info := env.find? d then
              line #[Json.str "data", Json.str d.toString, Json.str (← exactData w info)]
        line #[Json.str "requested", Json.str n.toString, record]
    unless legacy do
      for h in helpers.toList.toArray.qsort Name.lt do
        let some c := env.find? h | continue
        let (reach, memo) := (proofReach env env.header.moduleNames requested h).run reaches
        reaches := memo
        let (uses, umemo) := (helperUses env env.header.moduleNames requested h).run usesMemo
        usesMemo := umemo
        line #[Json.str "helper", Json.str h.toString, ← helperEntry w c reach uses]
    let names := env.header.moduleNames
    for (n, c) in env.constants.map₂.toList ++ env.constants.map₁.toList do
      let some m := moduleOf? env names n | continue
      unless inProject m && isPublic env c do continue
      line #[Json.str "project",
        Json.mkObj [("name", n.toString), ("kind", kindOf env c), ("module", m.toString)]]
    line #[Json.str "end"]
  let ctx : Core.Context := { fileName := "<export>", fileMap := default, maxHeartbeats := 0 }
  let ((), _) ← (run.run').toIO ctx { env }
  out.flush
  return 0
