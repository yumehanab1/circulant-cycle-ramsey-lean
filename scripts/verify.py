#!/usr/bin/env python3
"""Build a fresh copy of the Lean project and audit its public theorems."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter
import tomllib

ROOT = Path(__file__).resolve().parents[1]
PIN = "leanprover/lean4:v4.36.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|bv_decide|bv_check)\b")
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")


def inventory():
    if (ROOT / "lean-toolchain").read_text(encoding="utf-8-sig").strip() != PIN:
        raise ValueError(f"Expected toolchain {PIN}")
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    if config.get("require") or manifest["packages"]:
        raise ValueError("Only the bundled standard library is allowed")

    names = set()
    for folder, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake", "__pycache__"}]
        for file in sorted(files):
            if not file.endswith(".lean"):
                continue
            path = Path(folder) / file
            namespaces = []
            for number, source in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
                if match := FORBIDDEN.search(source):
                    raise ValueError(f"{path.relative_to(ROOT)}:{number}: forbidden token {match[0]}")
                if match := re.fullmatch(r"namespace (\S+)", source):
                    namespaces.append(match[1])
                elif namespaces and source == f"end {namespaces[-1]}":
                    namespaces.pop()
                elif match := re.match(r"\s*(?:protected\s+)?theorem\s+([^\s({:]+)", source):
                    names.add(".".join([*namespaces, match[1]]))
    if not names:
        raise ValueError("No export declarations found")
    return names


def run(cwd, env, *args):
    proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", check=False)
    print(proc.stdout, end="", flush=True)
    if proc.returncode:
        raise ValueError(f"Command failed ({proc.returncode}): {' '.join(args)}")
    return proc.stdout


def check_audit(report, expected):
    seen = set()
    for row in report.splitlines():
        if not (match := REPORT.fullmatch(row.strip())):
            if row.strip():
                raise ValueError(f"Unexpected audit output: {row}")
            continue
        name, used = match.groups()
        if name in seen:
            raise ValueError(f"Repeated audit for {name}")
        seen.add(name)
        extra = {a.strip() for a in (used or "").split(",") if a.strip()} - ALLOWED
        if extra:
            raise ValueError(f"{name}: disallowed axioms {sorted(extra)}")
    if seen != expected:
        raise ValueError(f"Missing: {sorted(expected - seen)}; unexpected: {sorted(seen - expected)}")


def main():
    expected = inventory()
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    if sys.platform == "win32" and not shutil.which("lake"):
        local_elan = ROOT.parent / "local-tools" / "elan"
        env["ELAN_HOME"] = str(local_elan)
        env["PATH"] = str(local_elan / "bin") + os.pathsep + env.get("PATH", "")
    lake = shutil.which("lake", path=env.get("PATH"))
    if not lake:
        raise ValueError("Put the pinned Lean toolchain's Lake on PATH")
    with TemporaryDirectory(prefix="circulant-ramsey-") as name:
        cold = Path(name)
        for file in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            shutil.copy2(ROOT / file, cold / file)
        shutil.copytree(ROOT / "lean", cold / "lean")
        version = run(cold, env, lake, "env", "lean", "--version")
        if not re.search(r"\bversion 4\.36\.0,", version):
            raise ValueError("Unexpected Lean version")
        start = perf_counter()
        build = run(cold, env, lake, "--no-cache", "--wfail", "build")
        elapsed = perf_counter() - start
        jobs = re.search(r"Build completed successfully \((\d+) jobs?\)", build)
        if not jobs:
            raise ValueError("Could not read Lake's build job count")
        print(f"Cold build: {elapsed:.2f} s; Lake jobs: {jobs[1]}", flush=True)
        check_audit(run(cold, env, lake, "env", "lean", "lean/Audit.lean"), expected)
    print(f"Verified {len(expected)} exported theorems; every axiom is on the allowlist.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(f"verify: {error}")
