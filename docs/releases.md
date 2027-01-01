# 版本与维护

## v0.2.2

[发布下载](https://github.com/65098/collatz-conjecture/releases/tag/v0.2.2) · [论文导入](imports.md) · [低位分布与同步](low-bits.md)

支持直接复核解压后的发行包。新增独立 Lake 工程导入测试及第二篇论文第 4 节的证明路线对照。

## v0.2.1

[发布下载](https://github.com/65098/collatz-conjecture/releases/tag/v0.2.1) · [许可与署名](citing.md)

第二篇论文增加 CC BY 4.0 许可说明。两篇原稿与证明保持不变。Lake 包、CFF、BibTeX 和标签使用同一版本号。

## v0.2.0

[发布下载](https://github.com/65098/collatz-conjecture/releases/tag/v0.2.0) · [更新记录](../CHANGELOG.md) · [引用方式](citing.md) · [验证范围](checks.md)

首次同时收录两篇论文的研究发行版。请使用带注释的 Git 标签或提交号标识研究快照。此快照的 Lake 包元数据为 0.1.0，保留原有 Lean 文件，研究发行版与包版本分别记录。

## v0.1.0

首个带标签的研究基线。Lean 4.30.0-rc2。主线入口为 [MainRoute.fromBound](../Supplements/MainRoute.lean)，统一预算的存在性仍然开放。

- [研究目录](README.md) 按主题组织文档。[复核表](../Supplements/README.md) 记录数学范围和修订。
- [日常命令](verification.md) 与 Actions 复用相同的外部对象。缓存提交由恢复脚本固定，缓存分支不用于开发。
- 旧路径可在 [整理前的提交](https://github.com/65098/collatz-conjecture/tree/bef4ede1974b0d499e788ad6497ae87766cd6e9d) 中查阅。

## 维护约定

使用带注释的 Git 标签 v主版本.次版本.修订号，研究快照版本以标签与 CITATION.cff 为准。发布前核对工具链、证明范围和文档链接，确认目标提交的 Actions 成功后创建标签。已发布的标签保持不变，修订使用新版本。研究版本号不代表开放命题的完成程度。
