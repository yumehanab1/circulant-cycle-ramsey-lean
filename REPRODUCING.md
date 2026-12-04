# Reproducing the Lean checks and paper

**Zixi Li** · [Apache-2.0](LICENSE)

## Verify the formalization

Install Python 3.11 or newer and make Lake from Lean 4.36.0 available. Elan uses the version pinned in [lean-toolchain](lean-toolchain). On the development Windows layout, if Lake is absent from PATH the verifier uses the adjacent `local-tools/elan/bin` installation.

From the repository root:

```sh
python scripts/verify.py
```

The verifier checks the Lean source for proof placeholders, custom axioms, native decision and SAT tactics, and verifies that Lake declares no external packages. It copies the source into a fresh temporary directory, runs `lake --no-cache --wfail build`, and runs [lean/Audit.lean](lean/Audit.lean) to compare the complete public theorem inventory and its dependencies against the allowlist. A successful Milestone 2 run reported **17.98 s**, **16 Lake jobs**, and **32 audited public theorems**. The time is for the cold build, excluding the subsequent audit, and depends on the machine. GitHub Actions is configured to invoke the same script.

Start with the [theorem map](README.md#results-and-lean-declarations), then look up the exact statement in its linked module. The paper's prime-based asymptotic estimate is a mathematical corollary of the checked coprime-palette bound and a classical prime estimate; the latter is outside the Lean development.

## Build the paper

With Tectonic on PATH, run the following from the repository root:

```sh
cd paper
tectonic --keep-logs main.tex
```

On the development Windows machine, use the local executable and keep its TeX cache in the repository (run from the root):

```powershell
New-Item -ItemType Directory -Force .lake/tectonic-cache | Out-Null
$env:TECTONIC_CACHE_DIR = (Resolve-Path .lake/tectonic-cache).Path
Set-Location paper
& 'C:\AI\g\local-tools\tectonic\tectonic.exe' --keep-logs main.tex
```

The checked version was Tectonic 0.17.0. Its first build may fetch TeX bundle resources; subsequent builds can use `--only-cached` once those resources are cached. Tectonic runs BibTeX for [references.bib](paper/references.bib) and writes `main.pdf` beside [main.tex](paper/main.tex). TeX resources are for typesetting only; the Lean checks do not depend on them.
