# 网络中的公平抽签与全局效率

**Fair Lotteries in Networks and Global Efficiency**

任意边上同质图的存在性、逐边公平的代价与计算复杂度

Aldrich Wang · University of Macau · 2026-11-29

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24652235.svg)](https://doi.org/10.5281/zenodo.24652235)

**Concept DOI**（始终指向最新版）：`10.5281/zenodo.24652235`　·　**Zenodo 记录**：https://zenodo.org/records/24652236

---

## 摘要

考虑一个由有限无向简单图描述的分配问题：每条边代表一类物品，两端对其估值可以不同，同一端对各份估值相同。每一份物品都必须落实到具体接收人，且只能公布一次抽签结果。本文证明：对任意这样的图，存在两个等概率的完整分配，使每个人的期望效用不低于其全市场估值的一半，从而实现事前无嫉妒；每个实现状态同时满足 EFX⁺ 与帕累托有效，且替代分配可以把物品交给任意第三人。结论可沿树逐叶扩展，允许新增边的物品逐件异质，并覆盖自然数与实数估值。

在此之上，本文刻画了两件事：

- **逐边公平的制度代价**：若制度额外要求每条边单独核算公平，则在纯环上，同时实现逐边事前无嫉妒、事后 EFX⁺、局部有效与全局 EFX⁺、全局帕累托有效，当且仅当至少有两条不同环边各只有一件物品。
- **计算复杂度**：构造上述分解所需的"带保留效用的最大福利复制分配"在无枝杈的环上有 $O(n(2M+1)^2)$ 的前缀最大值动态规划；在一般图上该判定问题是强 NP 完全的，即使在二分图、每条边只有一件物品的情形下依然成立；在二进制输入下，星形图已达 NP 完全。

## 仓库内容

| 文件 | 说明 |
| --- | --- |
| `Fair_Lotteries_Global_Efficiency_EN.pdf` | 英文稿（14 页，v1.1.0 新增） |
| `网络中的公平抽签与全局效率.pdf` | 论文正文（排版稿） |
| `网络中的公平抽签与全局效率.md` | 论文正文（Markdown 源） |
| `Forest.lean` | 两人存在定理与割点拼接 |
| `OneCycle.lean` | 逐边公平的单环边界 |
| `MixedCycle.lean` | 原单环复制证明与整数反例 |
| `GeneralGraph.lean` | 一般图主定理与异质树枝扩展 |
| `lean-toolchain` | 固定 Lean 版本 `leanprover/lean4:v4.8.0` |
| `verify.ps1` | 四个模块的 Lean 编译与 `sorry` 审计 |
| `reproduce.py` | 单环前缀动态规划实现（标准库） |
| `audit_graphs.py` | 40 个小图实例与 100 个星形归约实例的交叉核对 |
| `一般图研究与复核材料.zip` | 上述全部材料的打包 |

## 复核方法

**形式化检查**（需 Lean 4.8.0）：

```powershell
./verify.ps1
```

可用 `-Lean` 指定 lean 可执行文件位置。脚本会逐模块编译，并检查输出中不含 `sorryAx` 或 `declaration uses 'sorry'`。

**数值复核**（仅需 Python 标准库）：

```bash
python reproduce.py     # 单环前缀 DP，与穷举复制经济的最优总福利交叉验证
python audit_graphs.py  # 40 个小实例 + 100 个星形归约实例
```

主要定理的公理审计仅含 `propext`、`Classical.choice`、`Quot.sound`。

## 引用

见 `CITATION.cff`。Zenodo 归档后的 DOI 会写入本文件与 `CITATION.cff`。

## 许可

MIT，见 `LICENSE`。论文正文的著作权归作者所有。
