# 参与贡献

欢迎用中文或英文提交问题。每个改动围绕一个数学结论或一个可复现的工程问题展开。

## 提交数学问题

请附原稿章节、Lean 文件和声明名。写出期望命题与当前类型，标明量词顺序、时钟、端点和限制条件。若怀疑前提为空，请给出具体冲突或尝试构造的见证。有限实验请注明范围。

## 提交证明

1. 从 main 建立分支。核心证明放在 Proofs，独立补证放在 Supplements，论文正式声明放在 PaperI/lean。保留 Snapshot 与固定外部依赖的来源记录。
2. 在 PR 中列出实际证明的声明。写清新增假设、削弱条件的依据，以及原稿未覆盖的情况。涉及收敛时说明是否使用了 FinalBound 或等价命题。
3. 优先增加能排除错误量词或空前提的反例与实例。禁止使用 sorry、admit、新公理或跳过模块来获得绿色检查。
4. 补证变动后运行 `LC_ALL=C sha256sum Supplements/*.lean > Supplements/sources.sha256`，审阅清单差异。论文和桥接输入变更请先说明影响的对象与来源。
5. 运行 `bash verify_path.sh`。提交时附最终摘要及[逐项复核](Supplements/review)的对应记录。构建产物和本地路径请留在仓库之外。

Reviewers should compare the statement with its cited source, check that hypotheses are jointly satisfiable, and trace any use of a convergence criterion in both directions. Include a minimal reproducer and the exact Lean declaration when reporting a discrepancy.

## 文档维护

新增研究文档时选择 [docs](docs/README.md) 下的主题目录，并在目录页添加链接。将新文件加入 Git 暂存区后，运行 `python3 scripts/check_docs.py`。链接使用相对于当前文档的路径，命令默认从仓库根目录运行。[版本管理约定](docs/releases.md) 说明何时创建标签。
