# 循环距离染色与单色圈：项目进度

## 发布前终稿润色

- [英文论文](paper/main.pdf) 重编为 5 页，统一美式拼写，修正两色奇圈结果的文献归属，并补充四距冲突核的来历。Harborth–Krause 的 DOI 未获确认，保留原有书目信息。
- [中文研究手记](paper/ABSTRACT_ZH.md) 改写后排为 [2 页 PDF](paper/ABSTRACT_ZH.pdf)，第二页包含「我们怎样用 AI」。两份 PDF 的编译日志未报告缺字、溢出或未解析引用。
- Lean 源码未改动。终稿完成后运行 `python scripts/verify.py`：隔离冷构建 32.62 秒，16 个 Lake 作业，32 条公开定理全部通过公理白名单审计。未创建远端、未推送，托管 CI 尚未运行。

## Milestone 2：文档与论文初稿

**状态：完成，等待发布前复审。** 2026-12-04 在 `development`（Windows，卷序列号 7BEA-50FC）验收。

- **Lean：** 移除未被引用的 `Graph` 结构。新增 **1 条**公开定理 `CirculantRamsey.odd_exact`；它将截断 2 进赋值下界与二次幂上界合并为精确阈值：当 q ≥ 2、奇数 k ≥ 2^q+1 时，阶数 2^(q−1)(k−1) 存在避开染色，所有更大的阶数都强制单色 C_k。其余公开定理不变。
- **复验：** `python scripts/verify.py` 在 Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）上通过隔离冷构建，耗时 **17.98 秒、16 个 Lake jobs**；随后 **32 条公开定理**全部通过公理白名单审计。
- **文档：** [README.md](README.md) 提供定理与 Lean 声明对照，[REPRODUCING.md](REPRODUCING.md) 提供构建命令；[LICENSE](LICENSE) 使用 Apache-2.0 官方全文。内部交接文件由 Git 忽略。
- **论文：** 署名 Zixi Li；[英文初稿](paper/main.pdf) **5 页**，[LaTeX](paper/main.tex) 和 [BibTeX](paper/references.bib) 均为 ASCII，[中文说明](paper/ABSTRACT_ZH.md) 概述五项结果。Tectonic 0.17.0 在本地 TeX 缓存下完成编译：零编译错误、零 Overfull、无未解析引用；已逐页检查。论文将已形式化的互素调色板界与引用经典素数估计推出的渐近推论分开陈述。
- **发布复审：** 核对文稿与书目；Harborth–Krause 的 DOI 未获确认，未填写。托管 CI 尚未运行。未创建远端或推送。

### Milestone 2 完整公理审计

```text
'CirculantRamsey.doubleVertex_injective' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.doubleVertex_distance' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.autoDistances_double' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.smallDistance_conflictCore' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.auto_conflictCore' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.autoCore_threeColor' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.next_val' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.fin_injective_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.Circulant.distance_symm' depends on axioms: [propext]
'CirculantRamsey.Circulant.distance_of_gap' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.Circulant.distance_of_wrap' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.Circulant.distance_pos' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.Circulant.distance_bound' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.Circulant.contains_of_distances' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.Circulant.pigeonhole' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.C4_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.C4_lower' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.C4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.coprime_rectangle' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.coprime_palette_even_upper' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.threeColor_even_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.pow_dvd_iff_v2Cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.odd_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.twoDistances' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.odd_upper' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.odd_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.twoColor_odd_upper' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.threeColor_large_odd_upper' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.threeColor_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.threeColor_C7' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.threeColor_odd_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.threeColor_C3_at14' depends on axioms: [propext, Quot.sound]
```

## Milestone 1：已通过复审

五个证明模块已通过 Lean 内核检查；以下保留 Milestone 1 的验收和构造记录。

## 复现

```powershell
cd C:\AI\g\circulant-cycle-ramsey-lean
python scripts/verify.py
```

脚本需要 Python 3.11+ 和 Lean 4.36.0。Windows 上若 PATH 没有 Lake，脚本使用相邻的 `local-tools/elan/bin`；其他环境使用 PATH 上的 Lake。脚本在新建临时目录中复制源码，无缓存冷构建，再运行 `lean/Audit.lean`。CI 调用同一个脚本。

## 证明入口

| 模块 | 结果 |
| --- | --- |
| `Lower.lean` | `odd_lower`：任意 q ≥ 2、奇数 k ≥ 3，阶数 2^(q−1)(k−1) 上存在截断 2 进赋值避开染色。 |
| `PowersOfTwo.lean` | `twoDistances`：三段式简单圈；`odd_upper`：当 k ≥ 2^q+1，所有 N ≥ 2^(q−1)(k−1)+1 均强制，并导出二色、三色特例。 |
| `SmallOddThreeColor.lean` | `threeColor_C5`、`threeColor_C7` 用 14 个、8 个不绕回见证；`threeColor_odd_complete` 覆盖所有奇数 k ≥ 5；另审计阶数 14 上的三角形避开染色。 |
| `AutoCore.lean` | `auto_conflictCore`：奇数 k ≥ 9 时，阶数 4k−3 上的四距 S_k 六对均支持简单 k 圈。乘二依次将 2k−2、1、2k−4、2k−5 映到 1、2、5、7。 |
| `EvenDichotomy.lean` | `C4_exact`：阶数 2q+1 可避开、所有 N ≥ 2q+2 强制；互素矩形与调色板推论，三色时 m ≥ 2、N ≥ 5m+3 强制 C_(2m)，其中 C4 单独有 N ≥ 8 的更强结论。 |

### 冲突核构造修正

- {1,7} 仍用全正步走完一圈。{1,5} 若全用正步，总长度是 k+4r；它等于 4k−3 只可能在 k ≡ 1 (mod 4) 时成立。k ≡ 3 (mod 4) 时改以 +5, −1, +5 起步，再用正步走完一圈。
- {5,7} 的全正步总长度至少是 5k，大于 4k−3。改用反复的 +7, −5, +7 块（每块净前进 9），再接 +7 与 +5 正步。Lean 检查每条边的距离、顶点互异与闭合；这两处修改不改变定理的阶数、圈长或六对距离。
- C4 下界按步向分情况：混合步向必出现相邻抵消；同向四步要求 N | 4d，但 0 < 4d < 2N 且 N 为奇数，故不可能。

## 冷构建与公理审计

- 日期：2026-12-04；SystemId：`development`（运行卷 7BEA-50FC）。
- 工具链：Lean 4.36.0（Windows x86-64，release，`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）；仅依赖随工具链提供的 Std。
- `python scripts/verify.py`：冷构建 **16.45 秒**，Lake 报告 **16 jobs**；**31 条公开定理**全部通过白名单检查。源码未使用证明占位、自定义公理、原生判定或 SAT；有限显式见证由 Lean 的内核可归约判定检查。
- GitHub Actions 配置已写入，未在托管 runner 上运行；未创建远端、未推送。

```text
'CirculantRamsey.doubleVertex_injective' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.doubleVertex_distance' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.autoDistances_double' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.smallDistance_conflictCore' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.auto_conflictCore' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.autoCore_threeColor' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.next_val' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.fin_injective_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.Circulant.distance_symm' depends on axioms: [propext]
'CirculantRamsey.Circulant.distance_of_gap' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.Circulant.distance_of_wrap' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.Circulant.distance_pos' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.Circulant.distance_bound' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.Circulant.contains_of_distances' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.Circulant.pigeonhole' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.C4_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.C4_lower' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.C4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.coprime_rectangle' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.coprime_palette_even_upper' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.threeColor_even_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.pow_dvd_iff_v2Cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.odd_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.twoDistances' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.odd_upper' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.twoColor_odd_upper' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.threeColor_large_odd_upper' depends on axioms: [propext, Quot.sound]
'CirculantRamsey.threeColor_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.threeColor_C7' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.threeColor_odd_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'CirculantRamsey.threeColor_C3_at14' depends on axioms: [propext, Quot.sound]
```
