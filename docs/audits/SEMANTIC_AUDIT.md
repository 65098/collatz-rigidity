# 数学语义审计 · 2026-12-29

本次对两个本地工程作全量定理类型筛查，对关键数学链作人工复核、Lean 边界证明和有限反例检验。未逐条证明所有假设可满足，也未逐篇认证研究笔记。外部上游依赖和三个独立检查文件不计入下表。

| 范围 | 加载模块 | 定理声明（含生成证明） | 外层含命题参数 | 交给 omega 的声明 |
|---|---:|---:|---:|---:|
| 核心 | 439 | 9003 | 7689 | 1745 |
| External | 2361 | 22790 | 18645 | 6485 |

[脚本](../../scripts/scan_semantics.py)展开最外层量词和蕴含，检查显式 False、相反前提、已被闭合定理否定的相同前提和直接重用结论。另对非内部名、带命题前提且结论非字面 False 的声明，尝试用 omega 从前提推出 False。未成功时标为 omega-unresolved，包含不支持的表达式和求解失败。重复前提只作提示。两个非 False 结论的重复提示来自 TurnBudget.Net 构造器的自动单射引理，两组字段都带同一正性条件。核心分报告另按源码名称追踪私有定理，统计口径不同。

临时自测命中了矛盾不等式、互为否定的两项前提和旧平方窗口条件。自测不计入上表。未检出新的直接冲突。以 False 收尾的互斥证明单列。检查不能自动排除复杂渐近假设、联合量词、隐藏在定义中的矛盾或与猜想等价的未知条件。

## 边界

- [旧平方窗口](../../External/DensityFloor.lean) 整个前提已被否定，原充分条件已移除。下面三种情形仅排除部分参数。
- [FloorClock](../../External/FloorClock.lean) 的截止时间若最终不超过壳高，测试不可行。使用 equivalence 必须保留时钟下界。
- [GridOdd](../../External/GridOdd.lean) 固定 D=1、2 不可用。D=3 时，M=N·W(r) 的候选数至多 ⌊(2M+1)/3⌋，要求至少 ⌊2M/3⌋。仅 M≡1 (mod 3) 时可少一个。M=4、J=7 时 3 和 5 达标，7 未达标，恰好通过人数条件。
- [GridMoment](../../External/GridMoment.lean) 的 q=1 无法为正规模提供合格见证。q 可选，不能由此否定整个命题。
- 永久出口存在将给出反例。出口上界不提供存在性。单射轨道上的证明不覆盖非平凡周期。局部净输入可以为负。

## 复核

[核心](SEMANTIC_CORE.md) · [最终判据](SEMANTIC_TARGETS.md) · [中间定理](SEMANTIC_EXTERNAL.md) · [发布审计](RELEASE_AUDIT.md)

同一版本完成 `bash scripts/verify_full.sh` 后执行下列命令。可将 CORE_LEAN 设为 4.30.0-rc2 可执行文件绝对路径，DENSITY_LEAN_BIN 设为 4.30.0-rc2 的 bin 目录。默认使用 elan。

```bash
python3 scripts/scan_semantics.py
python3 scripts/audit_goal_semantics.py
python3 scripts/audit_intermediate_semantics.py
python3 scripts/audit_semantic_targets.py
```

输出 .lake/audit/core-semantics.tsv 和 .lake/audit/external-semantics.tsv，列为模块、声明、外层命题参数个数及标记。本次使用已有编译环境，未从零重建上游。
