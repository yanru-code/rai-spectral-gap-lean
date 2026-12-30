"""Rebuild this pinned Lean corpus. Use --check-inputs for offline preflight."""
import argparse
import collections
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LOCK = {
    "proof-inputs.json": "2c8c5013386f8f481b3a695378d594032a6e90cc97a93f26b1da15da464f588f",
    "lakefile.toml": "e39d89a092f833c234859ce25f336234cc7f3d4d91c756d6a1987463eab9506d",
    "lake-manifest.json": "8b060ab0f66213f2fcdac16b99238bbe10ff495bd3cc914b62a1e3764d7d4615",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
}
CHECKER = Path("checks/KernelEdges.lean")


def require(test, reason):
    if not test:
        raise ValueError(reason)


def source(name):
    return Path(*name.split(".")).with_suffix(".lean")


def content(rel, expected):
    item = ROOT / rel
    require(not item.is_symlink() and item.resolve().is_relative_to(ROOT), rel)
    data = item.read_bytes()
    require(hashlib.sha256(data).hexdigest() == expected, f"Digest mismatch: {rel}")
    return data.decode("utf-8-sig")


def plan():
    inputs = {p: content(p, sha) for p, sha in LOCK.items()}
    manifest = json.loads(inputs["proof-inputs.json"])
    modules = manifest["modules"]
    roots = tomllib.loads(inputs["lakefile.toml"])["lean_lib"][0]["roots"]
    require(sorted(roots) == sorted(modules), "Lake roots disagree with proof inputs")
    packages = json.loads(inputs["lake-manifest.json"])["packages"]
    pins = {entry["name"]: entry["rev"] for entry in packages}
    require(pins["mathlib"] == manifest["mathlib"], "Wrong Mathlib pin")
    dag = {}
    for name, (digest, _, _) in modules.items():
        lines = content(source(name), digest).splitlines()
        imports = {s.split()[1] for s in lines if s.startswith("import ")}
        dag[name] = {s for s in imports if s.split(".")[0] != "Mathlib"}
        require(dag[name] <= modules.keys(), f"Unlisted import in {name}")
    order = tuple(graphlib.TopologicalSorter(dag).static_order())
    code = content(CHECKER, manifest["checker"])
    imported = set(re.findall(r"^import ([\w.]+)", code, re.M)) - {"Lean"}
    base = {n for n in modules if modules[n][2] != "extension"}
    require(imported == base, "Wrong checker import set")
    counts = collections.Counter()
    for _, n, kind in modules.values():
        counts[kind] += n
    print(f"Inputs OK: {len(order)} compilation units + kernel checker. Queries: {dict(counts)}")
    return modules, order, pins


def queries(output, expected):
    pattern = r"'([^'\r\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    hits = re.findall(pattern, output)
    require(len(hits) == expected, f"Expected {expected} axiom reports, got {len(hits)}")
    for ident, names in hits:
        found = {s.strip() for s in names.split(",") if s.strip()}
        require(found <= ALLOWED, f"Unexpected axioms at {ident}: {found - ALLOWED}")
    require(not re.search(r"declaration uses .sorry.|\bsorryAx\b", output), "Incomplete proof")
    return len(hits)


def kernel(output):
    lines = output.splitlines()
    bad = [line for line in lines if line.startswith(("UNSAFE ", "MISSING "))]
    require(not bad, f"Dependency error: {bad[:3]}")
    axioms = {line[6:].strip() for line in lines if line.startswith("AXIOM ")}
    require(axioms == ALLOWED, f"Base axiom set changed: {axioms}")
    totals = [int(line[8:]) for line in lines if line.startswith("VISITED ")]
    require(totals == [63223], f"Unexpected base traversal size: {totals}")
    require(any(line.startswith("EDGE ") for line in lines), "Missing dependency edges")
    return totals[0]


def output_of(*args):
    return subprocess.check_output(args, cwd=ROOT, encoding="utf-8").strip()


def compile_unit(name, logs, env):
    rel = source(name)
    obj = (logs / rel).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    log = logs / (name + ".log")
    with log.open("xb") as stream:
        result = subprocess.run(["lean", "-j2", "-o", str(obj), str(rel)], cwd=ROOT,
                                env=env, stdout=stream, stderr=subprocess.STDOUT)
    require(result.returncode == 0 and obj.is_file(), f"Compilation failed: {log}")
    return log.read_text(encoding="utf-8")


def build(modules, order, pins):
    version = output_of("lean", "--version")
    require("version 4.36.0," in version and "611c117bfaf7" in version, version)
    external = []
    for name, rev in pins.items():
        pkg = ROOT / ".lake" / "packages" / name
        require((pkg / ".git").exists(), f"No checkout for {name}. Run lake exe cache get first.")
        require(output_of("git", "-C", str(pkg), "rev-parse", "HEAD") == rev, f"Wrong revision: {name}")
        external.append(str(pkg / ".lake" / "build" / "lib" / "lean"))
    logs = Path(tempfile.mkdtemp(prefix="rai-lean-")).resolve()
    print("Local logs and objects:", logs, flush=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(logs), *external]))
    total = 0
    for pos, name in enumerate((*order, "checks.KernelEdges"), 1):
        rel = source(name)
        print(f"[{pos}/{len(order)+1}] {rel}", flush=True)
        output = compile_unit(name, logs, env)
        if rel == CHECKER:
            visited = kernel(output)
        else:
            total += queries(output, modules[name][1])
    print(f"Complete: {len(order)} modules, {total} axiom reports, {visited} base dependencies visited.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-inputs", action="store_true", help="Only check files and import order")
    try:
        options = parser.parse_args()
        recipe = plan()
        if not options.check_inputs:
            build(*recipe)
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Verification stopped: {exc}")

