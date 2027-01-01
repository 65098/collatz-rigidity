# 前缀传递的单点检验与最优方差余项

2026-12-29。快捷映射 T，$I_h=[2^h,2^{h+1})$，$N=2^h$。本稿的有限图部分为纸笔证明。

## 前缀传递以及它对低处单点的灵敏度

据 [rStation 64 §4](https://rstation.ai/problems/collatz/papers/64)，若 $0\le p<2^r$，写 $a_p=T^r p,\ q_p=3^{O_r(p)}$，其中 O 数奇输入。则 $T^r(p+2^r s)=a_p+q_p s$。对完全不变标签 f，$L=2^{h-r-1}$，
$$
 B_{h,r}(f)=\frac1{4\cdot2^r}\sum_{p<2^r}
 \left[\frac1L\sum_{L\le t<2L}(f(a_p+2q_pt)-f(a_p+(2t+1)q_p))\right]^2 .
$$
一般标签右侧精确等于 $B_{h,r}(f\circ T^r)$。这不是跨 p 的有符号和，首要问题是同一 p 内不同 t 的交叉项。最高层 L=1 根本没有这种消去。即使 f 为有限时钟标签，也要相应扣去 r 步，不能擅自从端点再运行同一时长。

令 $f=1_{\mathrm{Hits}\ 5}$，$h\ge2$。在全部 $x\in I_h,0\le r<h$ 中，传递时唯一改变颜色的是
$$
  x=5\cdot2^{h-2},\qquad r=h-1.
$$
事实上若在 $i<r$ 见 5，则 $N\le x\le 5\cdot2^i$，所以 $i=h-2$。若路上曾有奇步，$3x\le 5\cdot2^i$ 不可能成立，故全偶。此点下一步为 8，之后不会再见 5。配对点 $7\cdot2^{h-2}$ 在 h−1 步到 11，随后会到 5。最高层的这一对由同色变异色。因此
$$
 B_{h,r}(f\circ T^r)-B_{h,r}(f)
   = 1_{r=h-1}\,2^{-h-1}.
$$
故即使要求误差对所有 r 求绝对值之和后仍按指数衰减，也不足以排除正方差。若只以这些传递误差的非负加权和与 $o(1)$ 控制总方差，则最高层系数至少要达到常数乘 $2^h$。这里的权重是对**前缀误差**的权重，与下面的原图边权不同。

## 直接使用原图低位边的有限不等式

在壳中每个源取到 $D=\lfloor97(h+2)/20\rfloor$ 的真实路径。把所有经过的边取并，忽略方向，去掉重边与自环。每个连通块 j 取任意生成树，令 $n_j$ 为该块内壳源数，$p_j=n_j/N$。树边 e 两侧的壳源数是 $k_e,n_j-k_e$。定义
$$
 w_e=\frac{k_e(n_j-k_e)}{N n_j},\qquad
 R_h=\max_J p_J(1-p_J),\quad p_J=\sum_{j\in J}p_j .
$$
未选边权取零。每条树边仍取真实的某一方向。对所有二值函数 f，
$$
 \boxed{\operatorname{Var}_{I_h} f\le
 R_h+\sum_{e=(z,Tz)}w_e|f(z)-f(Tz)|^2.}
$$
证明：全方差分解中，组间项是组均值向量在分布 p 下的方差。它是凸函数，故在立方体上最大值由某个顶点实现，至多 $R_h$。组内项等于各组无序异色源对数除以 $Nn_j$ 后的和。每对的唯一路径至少经过一条变色边，按边求和即得。若允许一般 [0,1] 值，使用 Cauchy 可将上面的每个权重乘所在树的直径。

对于只允许这些有限路径边的任意非负权重，$R_h$ 是能达到的最小统一加性余项。确实，把每个连通块染为实现最大值的常色即可令所有梯度消失。若只有一块且该图为树，切断某一边并将两侧分别染色，恰好取等。因此对该情形每条边的权重都最小。对 Hits 5 仅边 5 到 8 有非零梯度。若要求统一余项趋零，[FloorDefect.persistent](../../External/FloorDefect.lean) 迫使该边权有正下界。

## 余项的极限与真正缺口

写 $\lambda_b$ 为真实合流类最小成员 b 的极限质量。则
$$
 \lim_h R_h=\sup_{S\subseteq\mathbb N} \lambda(S)(1-\lambda(S)).
$$
证明：每个有限图块包含于一个真实类。[FloorMeet.pair](../../External/FloorMeet.lean) 说明同一真类在同一壳里除例外集外的所有源都在同一有限图块。因此任一图块并的源比例与某个真实类并的源比例差至多为例外集比例。反向真类并可精确表达成图块并。函数 $p(1-p)$ 在单位区间是 1-Lipschitz。再由 [FloorLaw.variation](../../External/FloorTV.lean) 对全部类并的一致控制即得，不必交换无限上确界与逐点极限。

所以最精确的梯度收费仍留下一个可计算但未控的余项。若 $m=\max_b\lambda_b\ge1/2$，余项极限恰为 $m(1-m)$。若 $m<1/2$，可把质量逐项累加到首次达到 1/4，此时不超过 3/4，余项至少 3/16。极限为零恰要求所有质量落在单个类上。由于 1 的类和任何另一个非空类都有正下密度，仍需独立证明高壳有限图有一个覆盖比例趋于 1 的块。这一结论没有由权重本身得到。

## 五项公开材料的适用范围

1. [Petojević–Tamura](https://arxiv.org/abs/2611.39424) 控制等时且相同奇步数的平衡合流失败。位移 $2^r$、步数 h 时上界为 $O(\sqrt{(1+r)/h})$。不同颜色必不合流，反推不成立。
2. [rStation 64，v3](https://rstation.ai/problems/collatz/papers/64) 给精确前缀转移和精确自动性结论。随 h 增长的自动机不满足同一自动机识别无限集合的条件。
3. [rStation 170](https://rstation.ai/problems/collatz/papers/170) 在奇时刻取窗口，还要对高度平均。带偏置的独立奇偶过程表明均匀窗口不能反推奇步率。
4. [Wang 定理 1.1](https://hexagonmath.org/pdf/2612.08529v1#page=2) 对记录样本的三进精度、内部位总宽、后续串长度和区间缩短共享线性预算。内部位块还需间隔条件。单个记录样本的边缘律不能直接控制同一 p 的两项乘积。作者注明形式化有两项外部丢番图输入，未在本工程重建。
5. [Plasma Part VII](https://github.com/plasma-ai/collatz/blob/main/paper/README.md) 的读数器固定进制、状态数和扫描轮数。项目说明将形式陈述与证明分开。这里没有把有限状态障碍作为公理。

[FloorBitsShadow](../../External/FloorBitsShadow.lean) 已给真实反例的三进公差平方平均。[FloorDefectTop](../../External/FloorDefectTop.lean) 与 [FloorShadowDefect](../../External/FloorShadowDefect.lean) 验证了唯一例外点、修正项及持续正下界。有限图证明可与二号的低位七边推导（工作区笔记 Q2_低位七边的锐Poincare界与跨类余项.md） 对读。
