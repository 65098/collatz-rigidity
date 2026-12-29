# 固定双时钟的剩余类排除与排序障碍

2026-12-29。区分已编译的有限估计、使用研究稿的条件推论和待证的反集中。设 S 为奇数加速映射，从奇单位 y 出发逆读 n 个除二指数，总和 d，记 $a=3^n/2^d$，真实起点为 b。每词归一化质量 a，对应的折损倒数质量为 a/y。

## 固定目标下的算术多样性

[Wang 的定理 1.1–1.2](https://hexagonmath.org/pdf/2612.07147v1) 对正合成全体的最小代表元等坐标给联合分布，模数预算随精度要求变化。指定 y 则需整个模 $3^n$ 的合法性选择。为规避在小概率事件上直接条件化，可用以下单侧估计。

[CapResidue.slow_bound](External/CapResidue.lean) 已编译。在任何合法词子集上，假定每个逆前缀满足 $H_j\ge1.9j-B$。对任意正模数 M 和坏类集合 E，有
$$
 \sum_{b\bmod M\in E}a\le |E|(4\cdot2^B/M+a).
$$
证明用 $y-4\cdot2^B\le ab\le y$，以及不同逆词给不同 b。被排除的 E 可依赖 y,n,d 和所选词表。此界不要求低位独立，M 可取二、三的幂的乘积。

若二号双时钟稿（工作区笔记 Q2_临界对数截断的逐单位双时钟下界.md） 的主下界成立，取 B=0，每个中央 d 的归一化质量至少 $c/\sqrt n$。取 $M\le 2^d/3^n$，则至少占据 $cM/(5\sqrt n)$ 个不同剩余类，任意 $|E|\le cM/(10\sqrt n)$ 的排除后仍保留一半下界。对 $d=2n+O(\sqrt n)$ 可用任意 $M\le 2^{\gamma n}$，固定 $\gamma<\log_2(4/3)$。同一不等式对每个目标分别成立，却不要求各目标实现相同剩余类。此处的多样性是祖先的，不能据此排除主干连续命中特殊位置。

**复核细节。** 二号初稿 §5 取 $i+\lfloor i/4096\rfloor\le N$ 的最大 i，原 $k_i=\lfloor i/32\rfloor$ 可能大于余长 $N-i$。全程改用 $k_i=\min(\lfloor i/32\rfloor,N-i)$。饱和后 $1+k_{i+1}=k_i$，混合差恒零，越界估计仍用原精度上界。末段直接 $k_i=N-i$。该修正不替代对截断 Fourier 包络、碰撞和局部极限的完整验证。[Wren 定理 2](https://rstation.ai/problems/collatz/papers/10/v3) 采用联合混合 J，未限定所有字母。

## 排序目标需要违反怎样的前缀条件

有限估计 [CapVirtual.mass](External/CapVirtual.lean) 已编译，以下排序应用为纸笔推论。对任意固定 n 和非负整数 B，全体前缀满足 $H_j\ge1.9j-B$ 时，即使不限制总和，归一化质量也至多 $C2^{B+2}/3$。取 $e=B+2$，选正奇单位 u 使 $2^e u\equiv 3y+1\pmod{3^{n+1}}$。这可由 2 的可逆性和调整奇偶得到。将 e 加在每个逆词开头。新的第一步得到的整数与 y 模 $3^n$ 同余，后 n 步合法性不变，且全部前缀达到 $1.9j$。新权重乘 $3/2^e$，由 [RecordBound.bound](External/RecordBound.lean) 即得。这里 u 是用于比较的附加根，不声称它在原主干中。

因此在无重复主干上，即使每个位置自行挑选 n，允许所有 d 相加，来自上述词的第 R 大折损质量也至多
$$
 C_x 2^B R^{-1/0.97}.
$$
理由是[已有低点计数](RECORD_INPUT.md)给 $\#\{i:y_i\le X\}\le C_x X^{0.97}$。取 $B=\lfloor\beta\log_2 R\rfloor$，若 $\beta+\tau<1/0.97-1$，则这些词在达到 $cR^{-1-\tau}$ 的位置只占 $O_x(R^{0.97(1+\tau+\beta)})=o(R)$ 个。若 R 个位置都达到该下界，则除去 o(R) 个，至少半数所需质量必须来自**某个前缀亏损超过 B 的词**。例如取 $\beta=1/40$，适用于 $0\le\tau<1/512$。总和落在中央窗与中途发生大幅亏损可以同时发生。下一步应跟踪第一次越界的实际节点，不能把严格慢词下界当成排序矛盾的充分来源。

## 两项外部工具的适用范围

[Silva](https://hexagonmath.org/pdf/2612.10637v1) 计 $T^d(2^d q+r)=3^n q+T^d(r)$ 关于商 q 的函数。固定 y,n,d 时 $0\le T^d(r)<3^n$，故 $q=\lfloor y/3^n\rfloor$，截距就是 $y\bmod3^n$。所有这些不同祖先属于同一个函数。例子为 $T^3(4)=T^3(5)=2$，均有一次奇输入，两个函数同为 $3q+2$。故直接按此截距去重会丢失质量。若比较固定 n,d 的不同目标，才有截距计数可用。

[Younso 定理 2](https://hexagonmath.org/pdf/2612.01860v1) 的指定奇落点 v 是首次进入不超过 a 时的奇部，截止时间从 $a^{20}$ 开始计算。若此前所有可能相交的主干点都不超过 a，则首次进低区前未接入这些点。无限主干在 a 之上的部分仍须另行排除。其上界控制有限截止时间内的到达，可用来分离延迟项，不能把无限时域的质量都算作准时到达。

## 同时包括非平凡周期的有限判据

[HarmonicThin.weak_iff](External/HarmonicCriterion.lean) 给出等价条件。任意 $\varepsilon>0$，有任意晚的 n，使每个正奇数集 $B\subset[1,2^n)$ 若 $1\notin S^n B$ 且 $|S^n B|\le\lfloor n/11\rfloor$，则 $\sum_{b\in B}1/b\le\varepsilon n$。

[反向构造](External/HarmonicObstruction.lean) 选一个不回到自身的坏奇单位，其后允许成环。不同深度的逆像互斥，传至同一时刻只需线性个终点。[正向上界](External/HarmonicUpperThin.lean) 用全体收敛假设控制折损修正及终点质量。此判据没有证明所需上界。三号分界（工作区笔记 Q3_CRITICAL_LIST.md） 为独立纸笔分析，指出低于临界高度的起点是关键。

## 接近临界斜率的越界条件

二号勘误（工作区笔记 Q2_双时钟勘误与线性前段筛除.md） 已采用剩余深度截断。三号的指数碰撞例（工作区笔记 Q3_SILVA_FIBERS.md） 说明正向切点前缀控制仍允许极大的真实重数。

以下为独立纸笔加强。记 $a_j=3^j2^{-H_j}$，$z_j$ 为从 y 逆走 j 步的节点。固定 $1/3<\gamma<1$，若所有非空逆前缀满足 $a_j\le D3^{-j^\gamma}$，其中 $D\ge1$，则任意长度 n 的这样的合法词归一化总质量至多 $C_\gamma D$。同一结论适用于条件 $z_j\ge y3^{j^\gamma}/D$，因 $a_j z_j\le y$。

证明。先限于任意有限词表。由 $a_{j-1}z_{j-1}-a_jz_j=a_j/3$，有 $0\le y-a_i z_i\le C_\gamma D$。设 $k_i=\lfloor i^\gamma\rfloor$，$q=1+k_{i+1}$。固定总和 $s\le10i$ 后端点互异且都在长度 $C_\gamma D/a_i$ 的区间。模 $3^q$ 每类至多 $1+C_\gamma D/(a_i3^q)$ 个。因 $a_i3^q\le9D$，用周期函数 $|\rho_q-\rho_{k_i}|$ 得该组混合成本 $O_\gamma(D k_i^{-6})$。所有组相加为 $O_\gamma(D i^{1-6\gamma})$，可和。总和超过 $10i$ 的组对充分大的 i 由 $q\le i$ 和 [RecordTail](External/RecordTail.lean) 付 $2^{-i}$。每层删最后一个字母后用含 $\rho_q$ 的前缀表支配，再按上述费用把 q 降至 $k_i$。有限初始段由 $2^{i+k_i}$ 支配。末步同 [RecordBound.raise](External/RecordBound.lean)，先删一位用 $\rho_1$，再比较至 $\rho_{k_{n-1}}$。对所有有限子表取上确界即得。没有用截断 Fourier 或联合局部极限。

取 $\gamma=1/2$ 及 $D=R^{1/40}$。若 R 个位置均要求至少 $cR^{-1-\tau}$ 且 $0\le\tau<1/512$，则除去 $o(R)$ 个位置，至少一半所需质量要来自某个 j 满足
$$
 z_j < y_i\,3^{\sqrt j}/R^{1/40}.
$$
只在 j 较小时保证相对 y 的真实下降，不能把任意大的 j 解释成绝对小点。这是对拟议排序下界的必要条件，尚未证明发散本身会迫使该下界成立。
