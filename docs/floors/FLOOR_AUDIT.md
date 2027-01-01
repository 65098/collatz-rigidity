# 首落表的量词、反例和可压缩部分

2026-12-29。令 $B_h=[2^h,2^{h+1})$，发源壳为 $B_h$，目标壳为 $B_{k-1}$，首次严格穿越 $2^k$ 的时刻为 $\tau_k$。全篇使用快捷映射。换成一般整数时，比例分母始终为 $2^h$。

## 已编译的估计

- [FloorRestart.bound](../../External/FloorRestart.lean) 对奇三进单位、任意目标名单 E、$3\le k,1\le u\le k$ 给出无时间上限的费用
$$100(0.965915)^u+32C u\left(2u^3 |E|/2^k+(u+1000)(0.999)^u\right).$$
C 为 [RecordAntichain.C](../../External/RecordAntichain.lean)。[FloorAll.null](../../External/FloorHits.lean) 允许所有正整数。名单占比趋零时，命中占比对任意起壳一致趋零。
- [FloorAll.deadline](../../External/FloorTime.lean) 在 $10h+18$ 快捷步后仍未严格低于 $2^k$ 的比例至多 $10(100(0.965915)^k+32000Ck(0.999)^k)$。不需要假设最终会下降。更锐利的平方根期限与熵指数仍属[纸笔版本](FLOOR_RESTART.md)。
- [BalanceLanding.constructTimed](../../External/BalanceLanding.lean) 给反方向的构造。任意 $m\ge1$ 且 $100(m+1)9^m\le2^k$ 时，在同壳 $h=k$ 存在 E 满足 $1/(48\cdot9^m)\le p=|E|/2^k\le1/(12\cdot9^m)$，至多 $2m$ 步内有至少 $mp$ 比例的起点首次落入 E。因而任意名单的上界至少需要一次对数放大。详见[平衡逆词](../clocks/BALANCED_LANDING.md)。Lean 构造末端仅要求三进单位。
- [FloorForce.force](../../External/FloorForce.lean) 使用外部正下密度桥。任一反例存在时，某固定 $\delta>0$ 对所有充分大 k、所有 $h\ge k$ 及所有 $|E|\le\delta 2^k$ 的名单都有效。大于 $\delta$ 比例的起点是反例，按时穿越并落在 E 之外的反例上。[FloorBarrier.prompt](../../External/FloorBarrier.lean) 允许预选多张总费用足够小的名单，同一批起点同时避开。

## 同一条轨道的多张表能压缩到什么程度

[FloorTable](../../External/FloorTable.lean) 只看 $t=\tau_k\le10h+18$ 的源。若从落点起到 d 步仍未见 1，且落点不在名单 E，源计入 $M_k(d,E)$。由 [FloorEven.full](../../External/FloorEven.lean)，只对未认证落点去重必然得到整个未认证目标壳，因为每个 y 有源 $2^{h-k+1}y$。这不保证每个 y 的原像比例相同。

设 $D\subset[K,h]$ 有限，$K\ge3$，$d_k\le d_*$。记 $J=\bigcap_{k\in D} M_k(d_k,E_k)$，U 为首次落入任一指定名单的源。直接逐源得到
$$M_K(d_*,\varnothing)\subseteq J\cup U.$$
因为 $\tau_k\le\tau_K$，若在 $\tau_k$ 起的 $d_k$ 步内见 1，那么见 1 的时间不可能早于 $\tau_K$，也不会晚于 $\tau_K+d_*$。若 $K\in D,\ d_K=d_*$ 且每个名单均在对应落点壳，则精确有
$$J=M_K(d_*,\varnothing)\setminus U.$$
因此 [FloorJoint.criterion](../../External/FloorJoint.lean) 虽然是等价判据，多次检查同一组嵌套门槛不会自动给出独立概率的乘积。若 $N_h(t)$ 为直接到 t 步未见 1 的源，则
$$N_h(d_*+10h+18)\subseteq J\cup U\cup\{\tau_K>10h+18\}.$$
上式允许空 D。当 $K\in D$ 时还有 $J\subseteq N_h(d_K)$。

## 不变集合的中间高度费用

对每个覆盖全部正整数反例的集合 P，记 $M_P(k,u)=\sum_{2^{k-1}\le z<2^{k+u},z\in P}1/z$。[FloorColor.harmonic](../../External/FloorColorHarmonic.lean) 在固定切点时间分别使用反链，避免按源壳逐个支付同壳回访误差。[FloorColorExplicit.pressure](../../External/FloorColorExplicit.lean) 给出若 x 是反例，则任意 $k\ge3,u\ge0$ 有
$$\eta\le2112\cdot43\, C x\,[M_P(k,u)+1000(0.999)^u].$$
P 可以取 D 步内未见 1 的集合。若右边代入 X 后严格小于 $\eta$，则 $[1,X]$ 已全部收敛。窗口检验只涉及有限轨道，常数 $\eta,C$ 仍为非计算实数，未给有效数值程序。此处没有建立使该不等式对任意大 X 成立的独立上界。

## 不含实常数的有限检验

[FloorClock.criterion](../../External/FloorClock.lean) 已编译。设 $d(h)=\lfloor97(h+2)/20\rfloor$。所有正整数收敛等价于
$$
 \forall C,K\in\mathbb N,\quad \exists h\ge K,\quad C\,|N_h(d(h))|<2^h .
$$
回推用 [TimedMinimum](../../External/TimedMinimum.lean) 的全轨道最小值时钟。若有反例，外部密度桥保证某个固定 C 和所有充分大 h 在任意时限均不能达到这个严格不等式。固定 h 的检验只涉及自然数有限运算，外层全称量词不能由有限次数试验验证。

[ShellWindow.rank](../../External/ShellWindow.lean) 另将首次接入上界扩展至最近 W 步，排除位置数和费用各乘 $W+1$。更早的共同历史仍作为单独项保留，见同文件 later。
