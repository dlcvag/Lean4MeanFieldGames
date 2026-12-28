"""Read Lean files as text: an outline of a file without its proofs, and a search of declarations.

Both answer in seconds and load nothing, where `lean` needs about 5 GB to load Mathlib. `outline`
prints what a file states and leaves out how it proves it: over the whole project that is 38% of
the lines (measured on 9 December 2026). `search` looks for declarations by name, in this project and in the pinned
dependencies, from an index that is built once for each Mathlib store.

Everything here reads text, so it is a finding aid and never a check. A name is put together
from the `namespace` lines above it, so it can be wrong under an unusual layout. Names that Lean
generates aren't indexed: a structure's fields and constructors, an anonymous instance, and the
additive form of a `to_additive` lemma unless the attribute names it.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import sqlite3
import sys
import time
from dataclasses import dataclass
from pathlib import Path

import project

WORK_ROOT = Path.home() / "WorkLocal" / "lean4mfg"
STORE_ROOT = WORK_ROOT / "mathlib-store"
INDEX_VARIABLE = "MFG_DECL_INDEX"  # Another folder for the indexes, as a test sets.
INDEX_VERSION = "2"
SIGNATURE_LIMIT, DOC_LIMIT = 400, 200
# Folders of a dependency that hold tests and examples, not its library.
NOT_LIBRARY = {"Archive", "Counterexamples", "MathlibTest", "BatteriesTest", "AesopTest",
               "DownstreamTest", "Wanted", "Cache", "docs", "scripts", "test", "tests", "widget"}

TOKEN = re.compile(r"--[^\n]*|/-|\"(?:\\.|[^\"\\])*\"|(?<![\w'.!?])'(?:\\[^\n][^'\n]*|[^\\'\n])'")
BLOCK = re.compile(r"/-|-/")
NOT_NEWLINE = re.compile(r"[^\n]")
ATTRIBUTES = r"(?:@\[[^\n]*\][ \t]*\n?[ \t]*)*"
MODIFIERS = r"(?:(?:private|protected|noncomputable|nonrec|public|unsafe|partial|scoped|local|meta)\s+)*"
KEYWORDS = (r"theorem|lemma|def|abbrev|structure|class[ \t]+inductive|class[ \t]+abbrev|class|"
            r"inductive|instance|opaque|axiom")
DECLARATION = re.compile(
    rf"^({ATTRIBUTES})({MODIFIERS})({KEYWORDS})\b[ \t]*(?:\(priority[^)\n]*\)[ \t]*)?"
    r"([^\s:({\[⦃]*)", re.M)
SCOPE = re.compile(r"^(?:@\[[^\n]*\][ \t]*)?(?:(?:noncomputable|public|private)[ \t]+)*"
                   r"(namespace|section|mutual|end)\b[ \t]*([^\s]*)", re.M)
CONTEXT = re.compile(r"^(?:variable|universe|open|export|include|omit|"
                     r"(?:local |scoped )?(?:notation|infixl?|infixr|prefix|postfix))\b", re.M)
COMMAND = re.compile(r"^(?:variable|universe|open|export|include|omit|set_option|attribute|example|"
                     r"macro|syntax|notation|local|scoped|infixl?|infixr|prefix|postfix|#\w+|alias|"
                     r"initialize|run_cmd|elab|deriving|suppress_compilation|irreducible_def|"
                     r"library_note|add_decl_doc|assert_not_exists|compile_inductive|unseal|seal|"
                     r"import|module|public|recall|grind_pattern|macro_rules|declare_\w+|"
                     r"register_\w+|builtin_\w+)\b", re.M)
PREFIX = re.compile(r"(?:\s*(?:open|set_option|omit|include|variable|universe)\b[^\n]*\bin\s*)*\s*\Z")
BODY = re.compile(r"[(\[{⟨⦃]|[)\]}⟩⦄]|:=|\bwhere\b|^[ \t]*\|(?=[^\n|]*=>)", re.M)
TO_ADDITIVE = re.compile(r"to_additive(?:\s*\([^)]*\))*\s+([A-Za-z_][\w.'!?]*)")
# Their body is what they state: a structure's fields, a definition's value.
WHOLE = ("structure", "class", "inductive", "class inductive", "def", "abbrev", "class abbrev", "opaque")
VALUE_LINES = 15  # Of a definition's value, in an outline.


@dataclass(frozen=True)
class Declaration:
    line: int
    kind: str
    name: str        # As written, and empty for an anonymous instance.
    full: str        # With the namespaces open where it is declared.
    private: bool
    doc: str         # The docstring's text, without its marks.
    statement: str   # From its attributes to where its proof or value starts.
    start: int
    end: int         # Where the declaration ends, with its proof.
    also: tuple[str, ...] = ()  # Other names it declares: a named `to_additive` form.


@dataclass(frozen=True)
class LeanFile:
    text: str
    imports: list[str]
    module_doc: str
    declarations: list[Declaration]
    context: list[tuple[int, int, str]]  # (position, line, text) of scope and `variable` lines.


def blank(text: str) -> tuple[str, list[tuple[int, int, bool]]]:
    """`text` with every comment and string literal replaced by spaces, so that positions and
    lines are unchanged, and its comments as (start, end, is a docstring). Block comments nest."""
    pieces: list[str] = []
    spans: list[tuple[int, int, bool]] = []
    at, n = 0, len(text)
    while True:
        m = TOKEN.search(text, at)
        if not m:
            break
        start, end = m.start(), m.end()
        if m.group() == "/-":
            depth = 1
            while depth:
                inner = BLOCK.search(text, end)
                if not inner:
                    end = n
                    break
                depth += 1 if inner.group() == "/-" else -1
                end = inner.end()
            spans.append((start, end, text.startswith("/--", start) and not text.startswith("/--/", start)))
        elif m.group().startswith("--"):
            spans.append((start, end, False))
        pieces.append(text[at:start])
        pieces.append(NOT_NEWLINE.sub(" ", text[start:end]))
        at = end
    pieces.append(text[at:])
    return "".join(pieces), spans


def body_start(code: str, start: int, end: int) -> int:
    """Where the proof or value of the declaration in `code[start:end]` begins: its first `:=`,
    `where` or pattern-matching bar outside every bracket. `end` if it has none."""
    depth = 0
    for m in BODY.finditer(code, start, end):
        token = m.group()
        if token in "([{⟨⦃":
            depth += 1
        elif token in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            return m.start()
    return end


def doc_text(comment: str) -> str:
    return comment[3:-2].strip() if comment.endswith("-/") else comment[3:].strip()


def read(text: str) -> LeanFile:
    """The declarations of a Lean file that start a line, in order, with what surrounds them."""
    code, spans = blank(text)
    lines = [0]
    for m in re.finditer(r"\n", text):
        lines.append(m.end())

    def line_of(position: int) -> int:
        low, high = 0, len(lines)
        while high - low > 1:
            middle = (low + high) // 2
            low, high = (middle, high) if lines[middle] <= position else (low, middle)
        return low + 1

    matches = list(DECLARATION.finditer(code))
    scopes = [(m.start(), m.group(1), m.group(2), m.end()) for m in SCOPE.finditer(code)]
    # A declaration ends where the next thing that starts a line begins.
    stops = sorted({m.start() for m in matches} | {s[0] for s in scopes}
                   | {m.start() for m in COMMAND.finditer(code)}
                   | {s for s, _, _ in spans if s == 0 or text[s - 1] == "\n"} | {len(text)})
    docs = sorted((end, start) for start, end, doc in spans if doc)
    found: list[Declaration] = []
    stack: list[tuple[str, str]] = []
    k = d = stop = 0
    for m in matches:
        while k < len(scopes) and scopes[k][0] < m.start():
            _, word, name, _ = scopes[k]
            if word == "end":
                if stack:
                    stack.pop()
            else:
                stack.append((word, name))
            k += 1
        while stop < len(stops) and stops[stop] <= m.start():
            stop += 1
        end = stops[stop] if stop < len(stops) else len(text)
        while d < len(docs) and docs[d][0] <= m.start():
            d += 1
        doc = ""
        if d and PREFIX.match(code, docs[d - 1][0], m.start()):
            doc = doc_text(text[docs[d - 1][1]:docs[d - 1][0]])
        kind = " ".join(m.group(3).split())
        name = m.group(4)
        space = [n for word, n in stack if word == "namespace" and n]
        full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(space + [name]) if name else ""
        cut = end if kind in WHOLE else body_start(code, m.end(), end)
        also = tuple(".".join(space + [n]) for n in TO_ADDITIVE.findall(m.group(1)))
        found.append(Declaration(line_of(m.start(3)), kind, name, full, "private" in m.group(2),
                                 doc, text[m.start():cut].rstrip(), m.start(), end, also))
    context = [(start, line_of(start), text[start:end].strip()) for start, _, _, end in scopes]
    for m in CONTEXT.finditer(code):
        after = [s for s in stops if s > m.start()]
        context.append((m.start(), line_of(m.start()), text[m.start():after[0] if after else len(text)].strip()))
    imports = re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", code, re.M)
    module_doc = next((text[s + 3:e - 2].strip() for s, e, _ in spans if text.startswith("/-!", s)), "")
    return LeanFile(text, imports, module_doc, found, sorted(context))


# ----------------------------------------------------------------------------------------------
# Outline


def resolve(root: Path, name: str) -> Path | None:
    """The Lean file a path or a module name means, in the library, a paper or a dependency."""
    for path in (Path(name), root / name):
        if path.is_file():
            return path
    for package, folder in dependency_folders(root):  # As `search` shows a dependency's file.
        if name.startswith(package + "/") and (folder / name[len(package) + 1:]).is_file():
            return folder / name[len(package) + 1:]
    rel = Path(*name.split(".")).with_suffix(".lean")
    bases = [base / tree for base in project.source_roots(root) for tree in ("lean", "")]
    bases += [folder for _, folder in dependency_folders(root)]
    for base in bases:
        if (base / rel).is_file():
            return base / rel
    return None


def shorten(text: str, limit: int) -> str:
    lines = text.split("\n")
    return text if len(lines) <= limit else "\n".join(lines[:limit] + [f"  … ({len(lines) - limit} more lines)"])


def outline(path: Path, shown: str, docs: bool = True, private: bool = True, limit: int = 40) -> str:
    """What a Lean file states, without its proofs: each declaration at its line, with its
    docstring, between the `namespace`, `section` and `variable` lines it depends on."""
    text = path.read_text(encoding="utf-8")
    parsed = read(text)
    kinds: dict[str, int] = {}
    for one in parsed.declarations:
        kinds[one.kind] = kinds.get(one.kind, 0) + 1
    count = ", ".join(f"{n} {kind}" for kind, n in sorted(kinds.items(), key=lambda item: -item[1]))
    out = [f"{shown}: {text.count(chr(10)) + 1} lines; {count or 'no declarations'}"]
    if parsed.imports:
        few = parsed.imports if len(parsed.imports) <= 12 else parsed.imports[:12] + ["…"]
        out.append("imports: " + " ".join(few))
    if docs and parsed.module_doc:
        out.append("\n/-! " + shorten(parsed.module_doc, limit) + " -/")
    items = [(position, line, text_, None) for position, line, text_ in parsed.context]
    items += [(one.start, one.line, "", one) for one in parsed.declarations if private or not one.private]
    for _, line, words, one in sorted(items, key=lambda item: item[0]):
        if one is None:
            out.append(f"\n{line:>5}  {words}".replace("\n", "\n       ").replace("\n       ", "\n", 1))
            continue
        out.append("")
        if docs and one.doc:
            out.append("       /-- " + shorten(one.doc, 12).replace("\n", "\n       ") + " -/")
        most = VALUE_LINES if one.kind in ("def", "abbrev", "class abbrev") else limit
        statement = shorten(one.statement, most).replace("\n", "\n       ")
        out.append(f"{line:>5}  {statement}")
    result = "\n".join(out)
    return result + f"\n\n({result.count(chr(10)) + 1} lines shown of {text.count(chr(10)) + 1}; proofs are left out.)"


# ----------------------------------------------------------------------------------------------
# The index of declarations


def index_root() -> Path:
    return Path(os.environ.get(INDEX_VARIABLE) or WORK_ROOT / "decl-index")


def store_key(root: Path) -> str:
    pin = project.pins(root)
    return f"{pin['lean'].split(':')[-1]}-{pin['mathlib'][:12]}"


def dependency_folders(root: Path) -> list[tuple[str, Path]]:
    """Each folder that holds a dependency's library source, as (package, folder): the packages
    of the checkout or of its store, and Lean's own `Init` and `Std`."""
    packages = root / ".lake" / "packages"
    if not packages.is_dir():
        try:
            packages = STORE_ROOT / store_key(root)
        except (OSError, KeyError, ValueError):
            return []
    found = []
    if packages.is_dir():
        found = [(package.name, package) for package in sorted(packages.iterdir()) if package.is_dir()]
    try:
        toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
        source = Path.home() / ".elan" / "toolchains" / toolchain.replace("/", "--").replace(":", "---") / "src" / "lean"
        if source.is_dir():
            found.append(("lean", source))
    except OSError:
        pass
    return found


def dependency_files(root: Path) -> list[tuple[str, str, Path, str]]:
    """Every library source file of the dependencies, as (package, module, path, the path as
    shown: below the packages' folder, so that it reads the same in every checkout)."""
    files = []
    for package, folder in dependency_folders(root):
        wanted = {"Init", "Std"} if package == "lean" else None
        for top in sorted(folder.iterdir()):
            if not top.is_dir() or top.name.startswith(".") or top.name in NOT_LIBRARY:
                continue
            if wanted is not None and top.name not in wanted:
                continue
            if not (folder / f"{top.name}.lean").is_file():
                continue  # A library has a root module beside its folder.
            for path in sorted(top.rglob("*.lean")):
                inside = path.relative_to(folder)
                files.append((package, ".".join(inside.with_suffix("").parts), path,
                              f"{package}/{inside}"))
    return files


def project_files(root: Path) -> list[tuple[str, str, Path, str]]:
    """Every Lean file of this checkout, as (part, module, path, path below the checkout)."""
    files = []
    for base in project.source_roots(root):
        part = "library" if base == root else base.name
        for tree in ("lean", "Challenges"):
            within = base / "lean" if tree == "lean" else base
            for path in sorted((base / tree).rglob("*.lean")):
                files.append((part, ".".join(path.relative_to(within).with_suffix("").parts), path,
                              str(path.relative_to(root))))
    return files


def rows_of(package: str, module: str, shown: str, text: str) -> list[tuple]:
    rows = []
    for one in read(text).declarations:
        statement = " ".join(one.statement.split())[:SIGNATURE_LIMIT]
        doc = " ".join(one.doc.split())[:DOC_LIMIT]
        for name in ((one.full,) if one.full else ()) + one.also:
            rows.append((name, name.lower(), one.kind, package, module, shown, one.line,
                         int(one.private), statement, doc))
    return rows


SCHEMA = """
create table if not exists meta (key text primary key, value text);
create table if not exists files (path text primary key, stamp text);
create table if not exists decls (name text, lname text, kind text, package text, module text,
    path text, line integer, private integer, statement text, doc text);
create index if not exists decls_path on decls (path);
"""


def open_index(path: Path | None) -> sqlite3.Connection:
    """An index file, or one in memory where the folder can't be written, as in a sandbox."""
    if path is not None:
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            db = sqlite3.connect(path, timeout=60)
            db.executescript(SCHEMA)
            if db.execute("select value from meta where key = 'version'").fetchone() != (INDEX_VERSION,):
                db.executescript("delete from decls; delete from files;")
                db.execute("insert or replace into meta values ('version', ?)", (INDEX_VERSION,))
                db.commit()
            return db
        except (OSError, sqlite3.Error):
            pass
    db = sqlite3.connect(":memory:")
    db.executescript(SCHEMA)
    return db


def refresh(db: sqlite3.Connection, files: list[tuple[str, str, Path, str]]) -> int:
    """Bring the index up to date with `files`: read those that are new or changed, and forget
    those that are gone. Returns how many files were read."""
    known = dict(db.execute("select path, stamp from files"))
    seen, changed = set(), 0
    for package, module, path, shown in files:
        seen.add(shown)
        try:
            status = path.stat()
        except OSError:
            continue
        stamp = f"{status.st_mtime_ns}:{status.st_size}"
        if known.get(shown) == stamp:
            continue
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        db.execute("delete from decls where path = ?", (shown,))
        db.executemany("insert into decls values (?,?,?,?,?,?,?,?,?,?)", rows_of(package, module, shown, text))
        db.execute("insert or replace into files values (?, ?)", (shown, stamp))
        changed += 1
    for gone in set(known) - seen:
        db.execute("delete from decls where path = ?", (gone,))
        db.execute("delete from files where path = ?", (gone,))
    db.commit()
    return changed


def project_index(root: Path) -> sqlite3.Connection:
    """This checkout's declarations, brought up to date with its files as they are now."""
    key = hashlib.sha1(str(root.resolve()).encode()).hexdigest()[:12]
    db = open_index(index_root() / f"checkout-{key}.sqlite")
    refresh(db, project_files(root))
    return db


def dependency_index(root: Path, say=print) -> sqlite3.Connection | None:
    """The declarations of the pinned dependencies. A store never changes, so its index is built
    once, in about a minute, and then only opened."""
    try:
        path = index_root() / f"{store_key(root)}.sqlite"
    except (OSError, KeyError, ValueError):
        return None
    if path.is_file():
        db = open_index(path)
        if db.execute("select value from meta where key = 'complete'").fetchone():
            return db
        db.close()
    files = dependency_files(root)
    if not files:
        return None
    say(f"Indexing {len(files)} files of the dependencies, once for this store ...")
    started = time.monotonic()
    partial = path.with_suffix(f".{os.getpid()}.partial")
    db = open_index(partial)
    refresh(db, files)
    db.execute("insert or replace into meta values ('complete', ?)", (str(len(files)),))
    db.commit()
    count = db.execute("select count(*) from decls").fetchone()[0]
    say(f"Indexed {count} declarations in {time.monotonic() - started:.0f} s.")
    if partial.is_file():  # Otherwise the index is in memory, for this run only.
        db.close()
        os.replace(partial, path)
        db = open_index(path)
    return db


def search(db: sqlite3.Connection, words: list[str], statements: bool = False, kind: str | None = None,
           limit: int = 30) -> tuple[list[dict], int]:
    """The declarations whose name has every word of `words`, whatever the case, best first, and
    how many there are in all. With `statements`, a word may be in the statement or the
    docstring instead. A name that is a word, or ends with one, comes first, then shorter names."""
    field = "lname || ' ' || lower(statement) || ' ' || lower(doc)" if statements else "lname"
    where, values = [], []
    for word in words:
        where.append(f"{field} like ? escape '\\'")
        values.append("%" + word.lower().replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_") + "%")
    if kind:
        where.append("kind = ?")
        values.append(kind)
    condition = " and ".join(where) or "1"
    total = db.execute(f"select count(*) from decls where {condition}", values).fetchone()[0]
    last = words[-1].lower() if words else ""
    order = ("(lname = ?) desc, (lname like ? escape '\\') desc, (lname like ? escape '\\') desc, "
             "length(name), name")
    escaped = last.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")
    rows = db.execute(
        f"select name, kind, package, module, path, line, private, statement, doc from decls "
        f"where {condition} order by {order} limit ?",
        [*values, last, "%." + escaped, "%" + escaped, limit]).fetchall()
    keys = ("name", "kind", "package", "module", "path", "line", "private", "statement", "doc")
    return [dict(zip(keys, row)) for row in rows], total


def render(found: list[dict], long: bool = False) -> str:
    out = []
    for one in found:
        mark = " (private)" if one["private"] else ""
        out.append(f"{one['name']}{mark}  [{one['kind']}, {one['package']}]  {one['path']}:{one['line']}")
        statement = one["statement"]
        if not long and len(statement) > 200:
            statement = statement[:200] + " …"
        out.append("    " + statement)
        if long and one["doc"]:
            out.append("    /-- " + one["doc"] + " -/")
    return "\n".join(out)


def search_command(root: Path, words: list[str], scope: str = "all", statements: bool = False,
                   kind: str | None = None, limit: int = 30, long: bool = False,
                   as_json: bool = False) -> int:
    """Print the declarations that match, this project's first. Exit status 1 if there are none."""
    note = (lambda text: print(text, file=sys.stderr))
    sources = []
    if scope in ("all", "project"):
        sources.append(("this project", project_index(root)))
    if scope in ("all", "deps"):
        db = dependency_index(root, say=note)
        if db is None:
            note("The dependencies' source wasn't found, so only this project is searched.")
        else:
            sources.append(("the dependencies", db))
    everything, shown = [], 0
    for label, db in sources:
        found, total = search(db, words, statements, kind, limit)
        everything += found
        if as_json or not total:
            continue
        shown += total
        more = f", the first {len(found)} shown" if total > len(found) else ""
        print(f"## {total} in {label}{more}")
        print(render(found, long) + "\n")
    if as_json:
        print(json.dumps(everything, ensure_ascii=False, indent=1))
    elif not shown:
        print("Nothing found. Fewer or shorter words match more, and --statements also looks in "
              "statements and docstrings.")
    return 0 if everything else 1
