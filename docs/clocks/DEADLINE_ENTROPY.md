# 整壳到固定低区的有限期限

2026-12-29，纸笔待复核。结合三号逆词反链（工作区笔记 Q3_FINITE_FOREST.md）和一号记录收费（工作区笔记 Q1_首次越界与主干低点的熵指数排序界.md）。

设 $g=2-\gamma,\ \gamma=\log_2 3,\ c=1-H_2(1/\gamma)$。令 $M=2^H,\ X=2^h,\ 3\le H\le h$。固定 $\varepsilon>0$，取期限
$$N=\lceil (1/g+\varepsilon)h+C_\varepsilon H\log(2H)\rceil.$$
则 $[X,2X)$ 内前 N 个 Syracuse 步含初值均不低于 M 的正奇起点数满足
$$\#\{\text{存留起点}\}\ll_\varepsilon X H^4\log^3(2H)\,2^{-cH}. \tag{1}$$

## 近端迟到源

固定 K>1，计 $M\le z<2^{KH}$。当前运行最小值 w 位于 k 壳，$k\ge H$。令 $d=k-H$，$b_k=\lfloor\theta d\rfloor$，$\theta>0$ 足够小。将 $T^k w\ge 2^{k-b_k}$ 标作坏记录。由 $T^k w<2\cdot 3^{J_k}$，必有 $J_k>(k-b_k-1)/\gamma$。完整壳二项尾给坏记录倒数和
$$\ll 2^{-ck+C(b_k+1)}\ll 2^{-cH-cd/2}.$$
在 $1/\gamma$ 的固定邻域取熵导数上界，定 $\theta$ 使 $C\theta<c/2$，小 k 用绝对常数吸收。沿 k 求和只付 $O(2^{-cH})$。

从 z 逐次走到第一个严格低于 $2^{k-b_k}$ 的位置。若 w 不坏，此次至多 k 个快捷步，新位置仍为运行最小值。下一壳余高至多 $d-\lfloor\theta d\rfloor-1\le(1-\theta)d$。故 $J=O_K(H\log(2H))$ 个快捷步内未低于 M 的源必命中过坏记录。固定坏记录 w、到达时刻 t、奇输入数 u，沿每个奇输入起的后缀倍率至多 1，故 $0\le w-3^u2^{-t}z\le u/3$。因 $w\ge M$ 且 $J=o(M)$，候选 z 的倒数和为 $O((1+u)/w)$，对 t,u 求和付 $O((1+J)^3/w)$。近端迟到源倒数和至多 $O_K(H^3\log^3(2H)2^{-cH})$。有偶点低于 M 时随后奇部也低于 M，奇步数不超过已用快捷步数。

## 任意大壳

先限奇单位 b。取 $a\in[1.9,2)$ 使 $1/(a-\gamma)<1/g+\varepsilon/2$。在前 N 个奇步取 $H_t-at$ 首个最大位置，$H_t$ 是前 t 个除二指数之和，$z=S^t b$。逆前缀指数和都严格超过 a 倍长度。慢前缀截距界给
$$b=2^{H_t}3^{-t}(z-\beta),\quad 0\le\beta<2,\quad (a-\gamma)t\le h+2-\log_2 z.$$
取 $C_\varepsilon$ 足够大，剩余 $N-t$ 至少为 $\lfloor\log_2z\rfloor+J$。若 $z<2^{KH}$ 由近端估计收费。否则令 $k=\lfloor\log_2 z\rfloor$，切后每个奇前缀指数和不超过 a 倍长度，故前 k 个快捷步有 $J_k\ge k/a$。该壳倒数和 $\le 2^{-k(1-H_2(1/a))}$。取 K 使 $K(1-H_2(1/a))>c$。所有可能切点倒数和因此为 $O_\varepsilon(H^3\log^3(2H)2^{-cH})$。

## 同一切点的不同深度

删去存在 $H\le s\le h$ 满足 $T^s b\in[X,2X)$ 的 b。由 $T^s b<3^{J_s}(2X/2^s+1)$ 知 $J_s\ge(s-2)/\gamma$，沿 s 求和总删除量 $O(X2^{-cH})$。剩余按 t 的宽度不超过 $h/3$ 的分段再按 t 模 H 分组，共 $O_\varepsilon(H)$ 组。固定 z 和组，两条逆词若可比则存在 $H\le l\le h/3$ 个奇步的同壳回访，快捷时长 $l\le s\le2l+1\le h$，已被删除。每组为真实反链。三号 §2（工作区笔记 Q3_FINITE_FOREST.md） 以停止叶冻结、[RecordBound.advance](../../External/RecordBound.lean) 和 [UnitUniform.floor](../../External/UnitUniform.lean) 给组内归一化质量 $O(1)$。每词质量 $(z-\beta)/b\gg z/X$，故每组至多 $O(X/z)$ 个起点。合并得 (1)。非单位奇 b 改用单位 $4b+1$，后继相同，h 增加 2 所多出的期限吸收到 $C_\varepsilon$ 中。

固定 H 时 (1) 不随 h 趋零。若 H 增大且 $H\log H=o(h)$，首项系数可任取大于 $1/g$ 的固定数，常数不对 ε 一致。反链与综合估计仍需形式化。

## 使用真实联合像的条件加强

三号多轮回推（工作区笔记 Q3_PULLBACK_AUDIT.md） 所指的 [Plasma Distinct images](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p05_non_reaching_orbits/sparse_values.tex#L973-L991) 的原文给出 $s_0=0.9082961851\ldots$。此处只采用其陈述，未验证证明。若某固定整数 l 在充分大 k 上，k 壳经 lk 步后的联合像 $(T^{lk}w,J_{lk}(w))$ 数不超过 $2^{sk}$，则任取 $0<\delta<1-s$，有
$$
 \#\{X\le b<2X\text{ 奇}:\min_{0\le i\le N}S^ib\ge M\}
 \ll_{\varepsilon,\delta,s,l} X M^{-\delta},
\qquad N=\lceil(1/g+\varepsilon)h+C_{\varepsilon,\delta,s,l}H\rceil .
$$

只替换近端部分。取 $0<\theta<1-s-\delta$，在 k 壳令坏记录表示前 lk 步中始终没有低于 $2^{k-\lfloor\theta k\rfloor}$。记 $R_i=2^i/3^{J_i}$。仿射式给
$$R_t T^t w=w+\tfrac13\sum_{i<t,\ T^iw\ {\rm odd}}R_i.$$
取 $t\le lk$ 使 $R_t$ 最大，则 $R_t(2^{k-\lfloor\theta k\rfloor}-lk/3)\le 2^{k+1}$，故充分大 k 时 $R_t\le4\cdot2^{\theta k}$。已知最终联合像后，加法误差至多 $4lk2^{\theta k}/3$，同一像只容纳 $O_l(k2^{\theta k})$ 个坏记录。k 壳坏记录倒数和为 $O_l(k2^{-(1-s-\theta)k})$。这里必须用全程未下降，单看最后一个状态无法限制中间的最大倍率。

好记录的下一壳下标小于 $(1-\theta)k$，从 $k<KH$ 开始只须 $J=O_{K,l,\theta}(H)$ 个快捷步。沿壳求和、运行最小值回推及同壳反链分组的多项式费用由 $1-s-\theta-\delta>0$ 吸收。远端只需重选 $K(1-H_2(1/a))>\delta$。若采用该外部稿则任意 $\delta<0.0917038148$ 可用，未给具体 l 或起效点。仅取一壳的二项尾版本，同样把 $b_k$ 改成 $\lfloor\theta k\rfloor$，可无此输入取得任意 $\delta<c$ 的同型线性期限。

**反链分组修正。** 三号复核（工作区笔记 Q3_DEADLINE_SQRT.md） 指出，当采用外部联合像且 $\delta>c$ 时，上述删除同壳回访的费用不再自动够用。此时将模 H 分组改为模 $D_0=\lceil A H\rceil$，其中 $cA>\delta$。只删 $D_0\le s\le h$ 的同壳回访。若 $D_0>h$，同一短段中同组的 t 必相同。组数仍为 $O_A(H)$。非单位起点的增量期限由扩大最终常数吸收。
