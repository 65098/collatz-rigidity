# 四臂联合容量与公开结果核查

2026-12-28。对应 [JointCapacityGoal.lean](../../External/JointCapacityGoal.lean)。本文为方便比较，给旧四臂路线中的一个充分条件命名为联合容量上界。工程还有别的充分条件，目前单独推进的 [DensityLanding.normalized](../../External/DensityLanding.lean) 计算首次落点的原像数，量词和权重与这里不同。

## 1　一个等价且可独立阅读的待证定理

所有变量均为非负整数，误差项允许有符号整数。记 $T(x)=x/2$（偶）或 $(3x+1)/2$（奇），$O_t(x)$ 为 $x,Tx,\ldots,T^{t-1}x$ 中的奇数个数。记 $L_a(x,t,y)$ 表示 $T^t x=y\le 2^a$，且对所有 $0\le u<t$ 有 $T^u x>2^a$。所有整数商向下取整，自然数减法截断到零。

**待证 PairBound**　存在 $n_0$，对所有 $n\ge n_0$，令
$$
H=\lfloor(n+1)^6/10\rfloor,\quad r=\lfloor H/3\rfloor,\quad
a=\lfloor7922H/10000\rfloor-r+\lfloor H/10^6\rfloor,\quad
E_p=\lfloor pH/10^6\rfloor .
$$
对所有满足以下条件的 $i,j,k,s,\ell,d,m$ 和有限集 $A$，统一有
$$
  |A|\le 2^{a-E_{89}} .
$$
同一个 $n_0$ 必须适用于全部参数。每个 $q$ 计一次，归一化权重 $2^{-a}$，无需 $A$ 连续。

1. $i,j<2^r$，$|i-j|\ge 2^{r-E_{44}}$，$|T^r i-T^r j|\ge 2^{\lfloor15H/100\rfloor}$。$O_r(i)=O_r(j)=k\le r$，且 $r\le 2k+\lfloor H/25\rfloor$。
2. $s\ge\lfloor53H/100\rfloor$，$s\ge a+\lfloor7H/100\rfloor$，$\ell\le s$，$1\le d\le\lfloor H/50\rfloor$，$r+s+d\le 5H$。设 $X(q)=T^ri+3^kq$，$Y(q)=T^rj+3^kq$，$Z(q)=T^s X(q)$，$f(q)=T^d Z(q)$。
3. $A\subset[0,2^a)$，$f$ 在 $A$ 上单射。每个 $q\in A$ 都满足 $T^sY(q)=Z(q)$，对每个 $u<s$ 则 $T^uX(q)\ne T^uY(q)$。两臂前 $s$ 步各有 $\ell$ 个奇步。
4. 每个 $q\in A$ 都满足 $Z(q)\equiv2\pmod3$，$O_d(Z(q))=m$，以及 $L_a(Z(q),d,f(q))$、$L_a(X(q),s+d,f(q))$、$L_a(Y(q),s+d,f(q))$。

**已证**　[half](../../External/JointCapacityGoal.lean) 给出 $|A|\le 2^a-\lfloor 2^a/2\rfloor$，因为首次下降后的不同落点在 $(2^{a-1},2^a]$ 内。与目标的差距对大 $n$ 为因子 $2^{E_{89}-1}$。上界所需的节省对 $H$ 是指数级的。即使能在同一集合上证明固定次幂的对数节省，仍有差距。

## 2　与四臂多层命题的精确关系

取上述 1–4，并要求 $|A|>2^{a-E_{89}}$。另取满足下列条件的所有参数和集合。完整谓词为 [Admits](../../External/JointCapacityGoal.lean)，其中把 [原 Family](../../External/ForestTriEarlyResult.lean) 的大集合见证 $B$ 暴露出来，去掉了对 $|B|$ 的严格下界。

- $100H<e<2^{E_{90}}$，$e\le16z$，$t=s+d$，$p=\ell+m$，$C=2^t z-3^{p+k}e\ne0$。记 $g_U(q)=2^t T^t U(q)-3^p U(q)$。取 $W\subseteq A$，$|W|>2^{a-E_{181}}$。每个 $q\in W$ 满足 $q+e\in A$、$f(q+e)=f(q)+z$，两臂 $U=X,Y$ 均有 $g_U(q+e)-g_U(q)=C$。
- 还要求已证的[余数上界](../../External/ForestDeltaResidue.lean) $|W|\le |R\cap(R-z)|(\lfloor(2^{a-1}-1)/3^{m+1}\rfloor+1)$，交集在模 $3^{m+1}$ 下计算。$R$ 为下述数对所有合格 $v$ 的像。取 $v<2^d$，$O_d(v)=m$，对所有 $u<d$ 有 $3^{m-O_u(v)}<2^{d-u}$。取像 $[T^d v+3^m((5-(v\bmod3))2^d\bmod3)]\bmod 3^{m+1}$。
- 取 $b+28\le\lfloor a/4\rfloor$，$V\subseteq W$，$|V|>2^{a-E_{183}}$，$\ell\ge\lfloor H/5\rfloor$。对每个 $q\in V$、$b\le j<b+28$，三张表 $U(q)=q,f(q),g_X(q)$ 均须满足，对每个 $0\le v<16$ 存在 $w\in W$ 使 $U(w)\bmod16^{j+1}=U(q)\bmod16^j+16^j v$。三个见证可以不同。
- 四臂为 $X(q),Y(q),X(q+e),Y(q+e)$。记 $D_j(q,v)$ 表示两落点 $f(q),f(v)$ 模 $3^j$ 相同、模 $3^{j+1}$ 不同。记 $P_j(U,q,v)$ 表示存在 $i\le t$，$O_i(U(q))>0$，$O_{t-i}(T^iU(q))=j$，并且 $T^iU(q),T^iU(v)$ 模 $2^{t-i}$ 不同。
- 对所有四臂 $U$、$q,v\in V$ 和 $j>\lfloor H/50\rfloor$，若 $D_j$ 和 $P_j$ 都成立，则存在 $i<s$ 满足上述两个奇步条件，且存在 $i\le u<s$ 使两条轨道在 $u$ 的奇偶不同。
- 固定四个位置中两个不同位置 $U,U'$，取 $B\subseteq V$。每个 $q\in B$ 至少有 $\lfloor H/100\rfloor$ 个不同的层 $\lfloor H/50\rfloor<j<\lfloor H/5\rfloor$。每层存在 $V$ 内一个完整的 $f\bmod 3^{j+1}$ 剩余类，大小严格超过 $2^{\lfloor14H/100\rfloor}$，其每个元素 $v$ 都满足 $D_j(q,v),P_j(U,q,v),P_j(U',q,v)$。类和层可依赖 $q$，两个位置固定，两臂的切点和分歧时间可不同。

令容量为固定 $n$ 时所有合格见证中 $|B|$ 的最大值，无见证取零。每个基准 $q$ 仅计一次，既不累加层数，也不累加见证 $v$。已证上界为 $2^a$，由 $B\subseteq A$ 和 half 还可取 $2^a-\lfloor 2^a/2\rfloor$。**待证 Bound** 为对所有充分大的 $n$，容量至多 $2^{a-E_{186}}$。

[collapse 与 equivalent](../../External/JointCapacityGoal.lean) 已证明，对每个 $n\ge2^{128}$，四臂超限当且仅当第一节的双臂超限。正向忘掉额外条件，反向依次使用 [平移配对](../../External/ForestRangePairs.lean)、[误差与落点差](../../External/ForestDeltaResult.lean)、[十六进制层](../../External/ForestTreeJoint.lean)、[三进制分支](../../External/ForestTriTreeJoint.lean)、[共同分歧](../../External/ForestTriJointResult.lean) 和[合流前分歧](../../External/ForestTriEarlyResult.lean)。这是存在性等价，不是说每个双臂见证的每个子集都有全部性质。多层信息可以用于反证，独立概率相乘没有依据。

[forced](../../External/ForestTriEarlyResult.lean) 从存在反例推出任意大的超限尺度。因此排除超限必须覆盖所有充分大尺度。仅在一列尺度上排除并不足以直接调用这个定理。[fromPair](../../External/JointCapacityGoal.lean) 把 PairBound 推到反例下密度为零。未证明猜想反推 PairBound。

## 3　与公开文献核对

| 原文 | 实际研究的量 | 与本地命题的差异 |
| --- | --- | --- |
| [rStation 355 v1，C1358](https://rstation.ai/problems/collatz/papers/355) | 有自然密度的最终不变二染色，固定仿射参数，一个二倍区间内的有向分歧。调和容量为二进 Haar 输入下调整后奇步数差绝对值期望的极限 | 本地 X、Y 已在 s 合流，对到达 1 标签必相同，见 sameLabel。跨 q 和 q+e 的永久分歧也没有假设。稿件没有适配变参数族的一致起始尺度 |
| [rStation 287，定理 2](https://rstation.ai/problems/collatz/papers/287) | 固定奇步权重、连续输入块合到同一个值的最大长度，允许优化时间 | A 可稀疏，各 q 的最终落点要求互异。连续块长度不能直接界定分散的配对数 |
| [Plasma AI §18](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p02_two_starts/pair_law.tex) | 平移对的永久不合流和标签条件律，涉及次幂级以下增长的平移 | 本地要精确时间合流，平移至少为 $2^{\lfloor15H/100\rfloor}$，源参数为受选的算术进程 |
| [Plasma AI §20](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p02_two_starts/several_tracks.tex) | 固定仿射族在共同二进位上的首次合流尾律及固定标签族的最后分组律 | 本地四个映射随 n 改变，要求两对同刻合流、首次落点、单射和层条件。对测试函数一致不等于对变化映射一致 |
| [rStation 429，Scope](https://rstation.ai/problems/collatz/papers/429) | 普通整数目标的前驱密度尾律 | 例外集可含全部周期目标及整条逃逸尾部，不能据此去掉特定未认证落点 |

355 的相邻情形与 [TurnSeries](../../External/TurnSeries.lean) 直接相关。若采用其主定理和所引密度输入，令 $g=h=c_0=0,c=1$。互补奇偶使第一步奇步差绝对值为 1，鞅绝对值期望不减，故 $H(0,1)\ge1$。若存在反例，两色密度均正，于是第 $j$ 个二倍区间内单向分歧比例渐近为正系数乘 $j^{-1/2}$，比仅有不可和更精细。这是条件性的文献推论，未接入 Lean。

355 页面的评审意见为接受，且指出 C87 引用材料不全。工作区另有局部复核与日期估计补文，均未成为主定理的完整形式验证。[Plasma AI 文档末段](https://github.com/plasma-ai/collatz/blob/main/paper/README.md) 明确该文 Appendix B 所对应 Lean 文件检查命题定义的类型。当前工程实际接入的是 [Mazur 的 ProofAtlas 前驱定理](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/)。以上文献对比不构成首创性检索或独立重证。
