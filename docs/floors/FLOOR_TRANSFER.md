# 任意两层间的出口质量比较

固定合流类 G。沿用一号短祖先笔记（工作区笔记 Q1_末次出口的短祖先与真实最低点后密度.md）。令 $E_j=\{y\in G:y<2^j\le m(Ty)\}$，$D_j=d(G\cap\{m\ge 2^j\})$，$d_j=\lfloor(j-1)/4\rfloor+2$。本文的 $D_j$ 为尾密度，不同于 [FLOOR_SLOW](FLOOR_SLOW.md) 的加权窗口。记
$$
 U_j(d)=\sum_{y\in E_j}v_d(y),\qquad B_j=2^j(\kappa D_j+U_j(d_j)).
$$

## 已形式化的独立收费

[FloorBranchForest](../../External/FloorBranchForest.lean) 对任何正奇单位 z 可排除一个指定的直接奇父，仍有大量在首次到 z 前全程严格高于 z 的来源。所有这些来源的最低点都是 $m(z)$。[FloorBranchFinite](../../External/FloorBranchFinite.lean) 允许只在考察段内要求互异，首次进环的例外单独支付。[FloorBranchWindow](../../External/FloorBranchWindow.lean) 给无重复射线上最后低于 N 到最后低于 2N 的段 $a,S a,\ldots,S^q a$：
$$
 N\sum_{i=1}^q \frac1{S^ia}\le C\sum_{b\in G,\ N\le b<2N}b\mu_b .
$$
这里所有高度只付同一份预算。对 $n_h=\#\{1\le i\le q:2^h N\le S^i a<2^{h+1}N\}$，左端至少 $\frac12\sum_{h\ge0}2^{-h} n_h$。故即使每一层单独没有超支，无穷多个高度带在同一段中分别接近各自的单层上界也不可能。

[FloorAtomAntichain](../../External/FloorAtomAntichain.lean) 控制同一最低点 b 的任意有限奇单位反链的倒数和，至多 $C\mu_b$。[FloorExitFiber](../../External/FloorExitFiber.lean) 和 [FloorExitMass](../../External/FloorExitMass.lean) 将它用于 d 步真实前驱。令 $F_j(d)$ 收集能在不超过 d 个奇步到 $E_j$ 的奇单位永久最低点，则 $U_j(d)\le C\sum_{b\in F_j(d)}\mu_b$，$d\ge1$。前提没有限制来源的总除二次数。

## 固定深度越过不同门槛（纸笔）

对任意 $1\le j\le k$ 及 $d\ge1$，有
$$
 U_k(d)\ll D_j+U_j(d). \tag{1}
$$
常数不随距离、类、深度变化。取 [RecordTree](../../External/RecordTree.lean) 的任意有限 d 步奇来源集，按实际乘积权 $\omega_d(z)/z$ 收费。先只算三进单位，因非单位 z 改 $4z+1$ 后下一奇点相同，原权为新权四倍，故至多损失五倍。

若 $m(z)\ge 2^j$，这些 z 构成反链。若两个不同点可达，沿轨道将先后两次到达 $E_k$，违反永久出口条件。用反链定理按最低点分组，得到 $O(D_j)$。这里同类是必要条件。

若 $m(z)<2^j$，其最后低于 $2^j$ 的点 b 必为奇单位，且发生在走完 d 个奇步时或之前。它是 $E_j$ 中的一点。固定 b 后，到 $E_k$ 的时长 r 唯一，因为一次到达后永久不回。于是所有此组 z 在同一深度 $d-r$ 到 b。舍去从 b 以后的乘积折损，这组总权至多 $v_{d-r}(b)$。当 $d-r>0$ 用 [UnitUniform.weighted](../../External/UnitUniform.lean)，为零时用单位点下界，均得 $O(v_d(b))$。对 b 相加即得 (1)，没有按 r 再付 d 份费用。

## 加深时钟和跨尺度传递（纸笔）

用二号的原子极值 (1)（工作区笔记 Q2_三进原子的临界极值与正代表元.md） $\|\rho_r\|_\infty\ll(3/2)^r$，对非负逆核迭代 d 次，得
$$
 \rho_{d+r}\ll (3/2)^r\rho_d.
$$
令 $d=d_j,\ r=d_k-d_j$，将这个估计和 (1) 各用一次。由于 $D_k\le D_j$，
$$
 \boxed{B_k\ll 2^{k-j}(3/2)^{d_k-d_j}B_j.} \tag{2}
$$
等价地 $2^{-j}(2/3)^{d_j} B_j$ 从任意较早层到任意较晚层只会增大至多一个绝对倍数。这里常数只用一次，逐层迭代会丢失这个性质。换回 B 的上界仍允许指数增长。

例如若 $B_k\ge 2^{\epsilon k}$，令 $\sigma=1+\tfrac14\log_2(3/2)$，那么在 $k-j\le\epsilon k/(2\sigma)$ 内都有 $B_j\gg2^{\epsilon k/2}$。在逃逸类中 $B_j\ge\eta$ 最终成立，所以
$$
 \log_2(B_k/\eta)=o(k)
 \quad\Longleftrightarrow\quad
 \sum_{j=\lceil k/2\rceil}^k\log_2(B_j/\eta)=o(k^2).
$$
逆向由 (2) 在上述区间和上半区的交集求和。若能独立证明该条件，由 [FLOOR_RAY](FLOOR_RAY.md) 式 (2) 与 $A_j\le B_j$ 得末次离开时长超线性。它本身仍允许缓慢逃逸。

## 有界逐层质量下的最小祖先（纸笔）

若所有充分大整数 N 上 $D_G(N)=\sum_{b\in G,N\le b<2N}b\mu_b\le K$，则任意充分大的 M 满足
$$
 d(G\cap\{m\ge M\})\le \sum_{i\ge0}K/(2^i M)=2K/M.
$$
假设 G 逃逸，令 $M_j=\min F_j(d_j)$，集合含实际主出口。由 [FloorExitDyadic](../../External/FloorExitDyadic.lean) 中的高度下界，$M_j\to\infty$。对给定的最小祖先用 [UnitUniform.triangle](../../External/UnitUniform.lean)，另一边用全出口质量上界，得
$$
 \eta\,2^j/M_j\le B_j\ll K\,2^j/M_j.
$$
同样对单个单位出口 y 有 $\eta/M_j(y)\le u(y)\ll K/M_j(y)$。此处用的是所有更高窗口共用 K 的假设。它在该假设下消去了一号 (5) 的时钟多项式损失，不能直接用于任意类。

## 加深损耗可以全部移除

本节强化 (2)，保留前面较弱证明用于对照。设 $1\le j\le k$，从低出口 $b<2^j$ 到高出口 $y\ge 2^{k-1}$ 至少走 $k-j$ 个奇步，因为 $S^r b\le 2^r b$。直接从高端以 $d_k$ 逆读，低端以前至多 $d_k-(k-j)\le d_j$ 步。因此对低端只用一次时钟比较即可。高侧的最低点在 $[2^j,2^k)$。于是
$$
 U_k(d_k)\le C(D_j-D_k+U_j(d_j)),\qquad B_k\le C'2^{k-j} B_j.
$$
见 [FloorTransferBand](../../External/FloorTransferBand.lean)、[FloorTransfer.scaled](../../External/FloorTransfer.lean) 与一号的多层反链（工作区笔记 Q1_跨门槛零深度损失与多层反链.md）。上文对数峰值传播斜率可直接取 1。

## 临界逆行深度

[FloorGrowthLoss](../../External/FloorGrowthLoss.lean) 证明正奇起点 $x+1<2^L$，$(2^q-1)L\le t$ 时
$$
 S^t x+1\le (3/2)^t(2/3)^q(x+1).
$$
每个翻倍时段都至少有一步不能增长，否则会有过高的二进整除性。[FloorCriticalLimit](../../External/FloorCriticalLimit.lean) 将它和短祖先密度上界结合。任意门槛 N 的出口子集 E，若沿序列 $A^t\le NA^q$ 且 $2^q=o(t)$，其中 $A=3/2$，则 $\sum_{y\in E}v_t(y)\to0$。例如 $N=2^j$，可取 $t=\lfloor j/\log_2 A\rfloor+\lfloor c\log_2 j\rfloor$，$0\le c<1$。未乘门槛，不能推出 $B_j$ 趋零。

### 纸笔加强

记 $\theta=\log_2 3,\ \gamma=\theta-1,\ p=1/\log_2\theta$。对任意互异奇段 $x_0,\ldots,x_r$，令 h 为除二指数至少 2 的步数。每串全 1 从 i 开始的长度至多 $\log_2(x_i+1)\le L+\gamma i$，$L=\log_2(x_0+1)$。故一次全 1 串加下一次断点把时间 i 至多推进到 $\theta i+L+1$。计末串得 $r\le(L+1)(\theta^{h+1}-1)/(\theta-1)$。由 [Q1SparseRun.finite](../../External/Q1SparseRun.lean) 控制互异段的倒数和，逐步乘积给
$$
 x_r\ll x_0 A^r 2^{-h}\ll x_0 A^r ((1+L)/(1+r))^p.
$$
对 $F_j(t)$ 中的固定最低点 a，取 r 为到达出口的时长，此前无重复，且 $A^r/(1+r)^p\ll A^t/(1+t)^p$。故
$$
 a(1+\log_2(a+1))^p\gg 2^j (1+t)^p A^{-t}.
$$
当上述 t 取 $0\le c<p/\gamma$，右边至少为 j 的正幂，所有候选最低点一致趋于无穷，因此出口总权仍趋零。此扩大范围未经 Lean 核验。
