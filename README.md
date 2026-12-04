# Monochromatic Cycles in Circulant Colorings

**Zixi Li** · [Apache-2.0](LICENSE)

This Lean 4 repository proves when a coloring determined solely by circular distance must contain a monochromatic simple cycle. A threshold here means forcing at **every** order from that point onward; an avoiding coloring at the preceding order establishes sharpness. The proofs use explicit vertices, congruences, and pigeonhole arguments. Lean 4.36.0 and its bundled Std library suffice: no SAT solver, external certificate, or Mathlib is needed.

## Results and Lean declarations

All declarations are in the `CirculantRamsey` namespace. Here `q` is the number of colors, `k` the odd cycle length, and `N` the number of vertices.

| Result | Lean declaration |
| --- | --- |
| For `q ≥ 2` and odd `k ≥ 3`, the capped 2-adic palette avoids a monochromatic cycle on `2^(q−1)(k−1)` vertices. | [`odd_lower`](lean/CirculantRamsey/Lower.lean) |
| For `q ≥ 2` and odd `k ≥ 2^q+1`, the exact threshold is `2^(q−1)(k−1)+1`. The upper bound uses a no-wrap cycle on two equally colored powers of two. | [`odd_exact`, `odd_upper`, `twoDistances`](lean/CirculantRamsey/PowersOfTwo.lean) |
| For three colors and odd `k ≥ 5`, the exact threshold is `4k−3`. In contrast, a circulant three-coloring on 14 vertices avoids monochromatic triangles. | [`threeColor_odd_complete`, `threeColor_C3_at14`](lean/CirculantRamsey/SmallOddThreeColor.lean) |
| For odd `k ≥ 9` at `N = 4k−3`, every pair in `{1, 2k−5, 2k−4, 2k−2}` supports a simple `k`-cycle. | [`auto_conflictCore`](lean/CirculantRamsey/AutoCore.lean) |
| For `q ≥ 1`, the square threshold is `2q+2`. Coprime distance palettes force even cycles via a two-row construction; for three colors, `N ≥ 5m+3` suffices for `C_(2m)`, `m ≥ 2`. | [`C4_exact`, `coprime_rectangle`, `coprime_palette_even_upper`, `threeColor_even_upper`](lean/CirculantRamsey/EvenDichotomy.lean) |

## Verify and read

From the repository root, run:

```sh
python scripts/verify.py
```

The isolated cold build takes about 17 seconds on the development machine (17.98 s in the Milestone 2 run). The script also audits every public theorem against `propext`, `Classical.choice`, and `Quot.sound`.

Read the [English paper](paper/main.pdf) or the Chinese research note ([Markdown](paper/ABSTRACT_ZH.md), [PDF](paper/ABSTRACT_ZH.pdf)). To compile the English paper with Tectonic on PATH:

```sh
cd paper
tectonic main.tex
```

[REPRODUCING.md](REPRODUCING.md) gives the pinned requirements, the Windows command, and the verification scope.
