"""The per-module cache of kernel-replay verdicts: keys and receipts. No Lean runs here.

A module whose compiled bytes are the same, and whose imports' compiled bytes are the same all the
way down, gets the same verdict from the same kernel. A receipt records that a module with a given
key passed a replay, and an incremental replay trusts the modules that have one and replays the
others (`docs/proposals/INCREMENTAL_REPLAY.md`, option (a)). `mfg.py` runs the checker and decides
who may write. This file computes the key and reads and writes the receipts, and trusts nothing
it can't parse.
"""
from __future__ import annotations

import hashlib
import json
import re
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path

# The version of the key and of this side of the cache. Changing it forgets every receipt.
VERSION = "replay-1"
CHECKER = "tools/lean/CheckReplay.lean"
KEY = re.compile(r"[0-9a-f]{64}")


class CacheError(RuntimeError):
    """The cache can't say which modules to trust, so nothing is trusted and the run fails."""


def file_sha256(path: Path | str) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as file:
        while block := file.read(1 << 20):
            digest.update(block)
    return digest.hexdigest()


AXIOM_CHECKER = "tools/lean/CheckAxioms.lean"
CHALLENGE_CHECKER = "tools/lean/CheckChallenge.lean"


def context(root: Path, kind: str = "replay") -> dict[str, str]:
    """What every key holds besides the modules: the checker, the toolchain, and the manifest,
    which fixes the revisions of Mathlib and TauCeti. `kind` `axioms` is for the cache of the
    environment check: its keys hold that checker's source too, and the replay checker's, which
    lists the compiled files for both, so a receipt of one check is never a receipt of the other.
    `kind` `challenges` is for the cache of the challenge checks, in the same way."""
    if kind == "axioms":
        checker = hashlib.sha256(VERSION.encode() + b"\0axioms\0" + (root / AXIOM_CHECKER).read_bytes()
                                 + b"\0" + (root / CHECKER).read_bytes()).hexdigest()
    elif kind == "challenges":
        checker = hashlib.sha256(VERSION.encode() + b"\0challenges\0"
                                 + (root / CHALLENGE_CHECKER).read_bytes()
                                 + b"\0" + (root / CHECKER).read_bytes()).hexdigest()
    elif kind == "replay":
        checker = hashlib.sha256(VERSION.encode() + b"\0" + (root / CHECKER).read_bytes()).hexdigest()
    else:
        raise ValueError(f"no cache of kind {kind}")
    return {"checker": checker,
            "toolchain": (root / "lean-toolchain").read_text(encoding="utf-8").strip(),
            "manifest": file_sha256(root / "lake-manifest.json")}


def parse_manifest(text: str, modules: list[str]) -> dict[str, dict]:
    """The output of `check_replay --manifest`: for each module, the compiled files read for it
    and its imports, the project's and the others. It must cover exactly the modules asked for."""
    rows: dict[str, dict] = {}
    for line in text.splitlines():
        if not line.strip():
            continue
        try:
            row = json.loads(line)
            name = row["module"]
            shaped = (isinstance(name, str) and row["parts"]
                      and all(isinstance(x, str) for key in ("parts", "project", "external")
                              for x in row[key]))
        except (ValueError, KeyError, TypeError):
            raise CacheError(f"the checker's manifest has a line that can't be read: {line[:200]}")
        if not shaped or name in rows:
            raise CacheError(f"the checker's manifest has a wrong or repeated line: {line[:200]}")
        rows[name] = row
    if set(rows) != set(modules) or len(set(modules)) != len(modules):
        odd = sorted(set(rows) ^ set(modules))[:5]
        raise CacheError(f"the checker's manifest doesn't cover the modules asked for: {odd}")
    return rows


def part_name(path: str) -> str:
    """`olean`, `olean.server` or `olean.private`: the part of a module a compiled file is, which
    is what the key names, since the folders differ from one checkout to the next."""
    name = Path(path).name
    if ".olean" not in name:
        raise CacheError(f"{path} isn't a compiled Lean file")
    return name[name.rindex(".olean") + 1:]


def part_hashes(manifest: dict[str, dict], workers: int = 4) -> dict[str, dict[str, str]]:
    """The SHA-256 of every compiled file the checker read, by module and by part."""
    files = [(module, path) for module, row in manifest.items() for path in row["parts"]]
    with ThreadPoolExecutor(max(1, workers)) as pool:  # hashlib releases the lock while hashing.
        digests = list(pool.map(file_sha256, [path for _, path in files]))
    found: dict[str, dict[str, str]] = {module: {} for module in manifest}
    for (module, path), digest in zip(files, digests):
        if part_name(path) in found[module]:
            raise CacheError(f"{module} has two files for one part: {path}")
        found[module][part_name(path)] = digest
    return found


def module_key(ctx: dict[str, str], module: str, parts: dict[str, str], imports: dict[str, str],
               external: list[str]) -> str:
    """The key of one module. `imports` gives the key of each project module it imports, so a
    change anywhere below it changes its key."""
    text = json.dumps([VERSION, ctx["checker"], ctx["toolchain"], ctx["manifest"], module,
                       sorted(parts.items()), sorted(imports.items()), sorted(set(external))],
                      ensure_ascii=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def keys(ctx: dict[str, str], manifest: dict[str, dict], hashes: dict[str, dict[str, str]]
         ) -> dict[str, str]:
    """Every module's key, in an order in which each module comes after its imports."""
    found: dict[str, str] = {}
    for start in manifest:
        stack = [(start, iter(sorted(set(manifest[start]["project"]))))]
        open_ = {start}
        while stack and start not in found:
            module, rest = stack[-1]
            for imported in rest:
                if imported not in manifest:
                    raise CacheError(f"{module} imports {imported}, which isn't being replayed")
                if imported in open_:
                    raise CacheError(f"{module} and {imported} import each other")
                if imported not in found:
                    open_.add(imported)
                    stack.append((imported, iter(sorted(set(manifest[imported]["project"])))))
                    break
            else:
                stack.pop()
                open_.discard(module)
                imports = {name: found[name] for name in manifest[module]["project"]}
                found[module] = module_key(ctx, module, hashes[module], imports,
                                           manifest[module]["external"])
    return found


def read_receipts(path: Path) -> set[str]:
    """The keys that have a receipt. A line that isn't a whole JSON object with a well-formed key,
    such as one cut short or damaged, is skipped, which is a miss: the module is replayed."""
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return set()
    found: set[str] = set()
    for line in text.splitlines():
        try:
            row = json.loads(line)
        except ValueError:
            continue
        key = row.get("key") if isinstance(row, dict) else None
        if isinstance(key, str) and KEY.fullmatch(key):
            found.add(key)
    return found


def trusted(manifest: dict[str, dict], found: dict[str, str], receipts: set[str]) -> set[str]:
    """The modules to trust: those with a receipt whose project imports are all trusted. So the
    trusted modules are closed under imports, and the replayed ones under importers. `found` is
    in the order `keys` gives, each module after its imports."""
    trust: set[str] = set()
    for module, key in found.items():
        if key in receipts and all(name in trust for name in manifest[module]["project"]):
            trust.add(module)
    return trust


def receipt_rows(ctx: dict[str, str], manifest: dict[str, dict], hashes: dict[str, dict[str, str]],
                 found: dict[str, str], replayed: list[str], declarations: dict[str, int],
                 by: str, tree: str) -> list[dict]:
    """One receipt for each module a passing run replayed. Only `key` is ever used for a hit: the
    rest says why a module was trusted and where the receipt came from."""
    at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    return [{"key": found[module], "module": module, "parts": hashes[module],
             "imports": {name: found[name] for name in sorted(set(manifest[module]["project"]))},
             "declarations": declarations.get(module), **ctx, "by": by, "tree": tree, "at": at}
            for module in replayed]


def append_receipts(path: Path, rows: list[dict]) -> None:
    """Append receipts, a line each, in one write. If the file ends in the middle of a line, that
    line is closed first, so that it spoils only itself."""
    if not rows:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    text = "".join(json.dumps(row, sort_keys=True) + "\n" for row in rows)
    with open(path, "a+b") as file:
        file.seek(0, 2)
        if file.tell():
            file.seek(-1, 2)
            if file.read(1) != b"\n":
                text = "\n" + text
        file.write(text.encode())


# ----------------------------------------------------------------------------------------------
# The cache of challenge checks: one receipt for each challenge that passed.
#
# `check_challenge` judges a challenge from its configuration file and from the compiled bytes of
# its challenge module and its solution module and of everything they import. A challenge's key
# holds exactly that: the configuration's bytes and the two modules' keys, which hold the bytes
# below them, under the context of kind `challenges`. A pass has a receipt. So does a challenge
# that is partly proved: the checker reported on every one of its targets, and each either passed
# or has no theorem yet in the solution. Any other failure is checked again every time, since it
# may be a failure of the run and not of the Lean.


def challenge_key(ctx: dict[str, str], module: str, config: str, challenge: str, solution: str) -> str:
    """The key of one challenge: `config` is the SHA-256 of its configuration file, and
    `challenge` and `solution` are the keys of its two modules."""
    text = json.dumps([VERSION, "challenge", ctx["checker"], ctx["toolchain"], ctx["manifest"],
                       module, config, challenge, solution], ensure_ascii=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def _names(value: object) -> bool:
    return isinstance(value, list) and all(isinstance(x, str) for x in value)


def cached_outcome(outcome: object, targets: list[str] | None = None) -> dict | None:
    """A challenge check's outcome in the form a receipt holds, or None if it has none. A clean
    pass has one: its result is `pass`, with the targets that passed and none left unproved. So
    has a partly proved challenge: its result is `fail`, some targets have no theorem yet, and no
    target is both passed and unproved. With `targets`, the challenge's own, an outcome of either
    kind must also account for exactly those, so that a check which stopped early, or failed a
    target for any other reason, leaves no receipt."""
    if not isinstance(outcome, dict):
        return None
    result, passed, unproved = outcome.get("result"), outcome.get("passed"), outcome.get("unproved") or []
    if not _names(passed) or not _names(unproved) or set(passed) & set(unproved):
        return None
    if result == "pass":
        if unproved or not passed:
            return None
    elif result != "fail" or not unproved:
        return None
    if targets is not None and sorted([*passed, *unproved]) != sorted(targets):
        return None
    detail = outcome.get("detail")
    return {"result": result, "detail": detail if isinstance(detail, str) else "",
            "passed": list(passed), "unproved": list(unproved)}


def is_partial(outcome: dict | None) -> bool:
    """Whether a cached outcome is of a partly proved challenge, and not a clean pass."""
    return outcome is not None and outcome["result"] != "pass"


def same_verdict(one: dict | None, other: dict | None) -> bool:
    """Whether two outcomes say the same: both of the same kind, with the same targets passed
    and the same unproved, or neither has an outcome to cache."""
    if one is None or other is None:
        return one is None and other is None
    return (one["result"], one["passed"], one["unproved"]) == \
        (other["result"], other["passed"], other["unproved"])


def read_challenge_receipts(path: Path) -> dict[str, dict]:
    """Each key that has a receipt, with the outcome it records. A line that can't be read, or
    whose outcome has no cached form, is skipped, which is a miss: the challenge is checked."""
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return {}
    found: dict[str, dict] = {}
    for line in text.splitlines():
        try:
            row = json.loads(line)
        except ValueError:
            continue
        key = row.get("key") if isinstance(row, dict) else None
        outcome = cached_outcome(row.get("outcome")) if isinstance(row, dict) else None
        if isinstance(key, str) and KEY.fullmatch(key) and outcome is not None:
            found[key] = outcome
    return found


def challenge_rows(ctx: dict[str, str], entries: list[dict], by: str, tree: str) -> list[dict]:
    """One receipt for each entry, `{module, key, config, challenge, solution, outcome}`, whose
    outcome has a cached form, given the entry's `targets` if it lists them. Only `key` and
    `outcome` are ever used for a hit."""
    at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    rows = []
    for entry in entries:
        outcome = cached_outcome(entry.get("outcome"), entry.get("targets"))
        if outcome is not None:
            rows.append({"key": entry["key"], "module": entry["module"], "config": entry["config"],
                         "challenge": entry["challenge"], "solution": entry["solution"],
                         "outcome": outcome, **ctx, "by": by, "tree": tree, "at": at})
    return rows
