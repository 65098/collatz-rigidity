# 从有限词表控制最后一次越界

下文提出的统一下界已经由 [UnitWord.uniform](../../External/UnitWordBounds.lean) 通过 Lean 验证，后续应用见 [UnitUniform](../../External/UnitUniform.lean)。

2026-12-29。接二号的统一下界推导（工作区笔记 Q2_六次边缘混合到统一单位下界.md）。以下是为 Lean 分工整理的纸笔论证。目标是用有限集合的包含和互补，避免在无限几何逆像树上逐个交换无穷和。编译入口见上方。

## 1. 逆向顺序与预算

写 $p_q=\rho_q$。对逆向正指数词 w 记
$$K_w f(y)={\bf1}_{w\text{ 合法}}3^{|w|}2^{-\sum w} f(I_w(y)),\quad K_A=\sum_{w\in A}K_w.$$
先走 u 再走 v，因此 $K_{u\mathbin{++}v}f=K_u(K_v f)$。包括空词。合法性以 [UnitWord](../../External/UnitWord.lean) 为准。对每个有限长度 d 词集 A，若所有词长均为 d，所需基本性质为

1. $K_A p_q\le p_{q+d}$。把 A 按第一个指数分组，对各后缀集归纳，再用有限单层不等式。
2. 若 f 模 $3^q$ 周期，则 $K_A f$ 模 $3^{q+d}$ 周期。一个周期上的平均值为 $\langle K_A f\rangle=\langle f\rangle\sum_{w\in A}2^{-\sum w}$。固定每个指数 e 时，$2^ey\equiv 1+3x\bmod 3^{q+1}$ 给出 x 与合法 y 的双射。于是可按单词归纳。

设 $A_i$ 为前缀总指数在 $2j\pm(j/10+B)$ 内的长度 i 词集，$h=\lfloor i/32\rfloor$。这些集合有限。按[平滑界](../../External/UnitWordSmooth.lean)，$8q\le i$ 时非负周期函数满足
$$K_{A_i} f(y)\le (3i+B+1)5\cdot 2^B\langle f\rangle.$$

## 2. 关键的有限交并估计

令 $G_i=K_{A_i}p_h$，$q=\lfloor(i+1)/32\rfloor$，$d=h+1$。先以边缘混合将 $p_h$ 换成 $p_{q+1}$。现需控制
$$K_{A_i}p_{q+1}-K_{A_{i+1}}p_q.$$
令 D 为总指数在 $2d\pm d/10$ 的长度 d 正词集，只检查总数。定义
$$R=p_{q+d}-K_Dp_q\ge0.$$
固定 $a\in A_{i-h}$。令 C 为所有长度 h 且 $a\mathbin{++}b\in A_i$ 的后缀 b。把 D 按前 h 个指数是否属于 C 分成 $D_1,D_0$。

* 对 $w\in D_1$，此前前缀已全部通过。最后一步也必通过，因为 a 末端的偏差至多 $(i-h)/10+B$，w 的偏差至多 $(h+1)/10$。故 $a\mathbin{++}w\in A_{i+1}$。
* 令 U 为 $D_0$ 的长度 h 前缀集。$C\cap U=\varnothing$。对每个前缀的有限末字母集使用单层支配，得 $K_{D_0}p_q\le K_U p_{q+1}$。于是
$$K_Cp_{q+1}+K_{D_0}p_q\le K_{C\cup U}p_{q+1}\le p_{q+d}.$$

移项得 $K_Cp_{q+1}\le R+K_{D_1}p_q$。对各 a 作用正算子 $K_a$ 后求和，拼接长度固定故不重复，得到
$$\boxed{K_{A_i}p_{q+1}-K_{A_{i+1}}p_q\le K_{A_{i-h}}R.}$$
这里的剩余 R 只由两个有限量之差定义。无需枚举无限多最后一步失守的词。即使 h 为 0，长度零的前缀集操作仍成立。

## 3. 两个平均值都能用有限立方体处理

长度 d、各指数位于 $[1,M]$ 的词总权精确为 $(1-2^{-M})^d$。删掉末端偏差超限的词，按双尾界剩余至少 $(1-2^{-M})^d-2(999/1000)^d$。剩余均在 D 内，令 M 趋于无穷只取标量极限，即得
$$\langle R\rangle=1-\sum_{w\in D}2^{-\sum w}\le2(999/1000)^d.$$
同理对 $A_i$ 在每个 j 对失败前缀用双尾界，其余 $i-j$ 个字母总权至多 1。并界得
$$\langle G_i\rangle\ge1-2(40/41)^B\sum_{j=1}^i(999/1000)^j.$$
取 B=500 足够。两步也可避免极限，对任意正误差选 M 使 $d2^{-M}$ 小于此误差，再用 Bernoulli 不等式。

## 4. 对接

$8(q+d)\le i-h$ 在 i 充分大时成立。由平滑界与六次混合，最后的越界差和更换深度的代价共至多
$$C_B(i+1)(h^{-6}+(999/1000)^h).$$
补齐深度 $n=i+h$ 或 $i+h+1$ 时直接用 $p_n\ge K_{A_i}p_{n-i}$。余下由 [UnitBudget](../../External/UnitBudget.lean) 和 [UnitCylinder](../../External/UnitCylinder.lean) 的条件接口承担。即使得到统一正下界，累计净增益的次线性上界以及非平凡周期问题仍需另外解决。
