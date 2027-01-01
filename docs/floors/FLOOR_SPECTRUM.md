# 全部永久最低点共用的时钟预算与分量谱

12 月 29 日。[上轮分数矩](../density/SPECTRUM_CAPACITY.md)的另一条证明，不调用 Long 的精确容量或 Plasma 谱定理。只有把谱解释为特定观察窗口的极限时才需要相应的极限定理。

## 1. 同时选择不同永久最低点

记 m(b) 为 b 的未来最小值，c(b) 为其合流类中的最小正整数，后者可能更小。若 m(y)=y，令
$$
 F_{y,j}=\sum_{\substack{b\ {\rm positive\ odd},\ m(b)=y\\
 \min\{i:S^i b=y\}=j}}\frac1b,\qquad A_y=\sup_{j\ge0}F_{y,j}.
$$
A 是无折损单时钟的峰值，与二号的反链容量不同。其余 y 置零。令
$r=1.93183,\ \nu=\log_2 r=0.94996814337\ldots,\ D=\log(4/3)$，并写
$U_L=\mathrm{ShellInput.cost}(L)/\mathrm{saved}=O((1+L)^6(r/2)^L)$。

[ShellFloorFirst.total](../../External/ShellFloorFirst.lean) 对每个 y 各自任选一个 j，先限在任意有限来源表。对有限多行同时作有限逼近，再放开行数，得到
$$
 \boxed{\sum_{y\ge 2^L} A_y\le U_L\quad(L\ge64).} \tag{1}
$$
从切点 z 开始仍能到达 y，且未来永远不低于 y，故 z 唯一决定 y。过同一个切点的来源属于同一行，剩余首达时长相同，切点前的深度因而相同。[ShellFloor.heavy](../../External/ShellFloor.lean) 处理提前抵达的切点，抵达后永久不低于 y 使其在整个壳长上仍满足同一个奇步数下界。计数不再乘目标数。

## 2. 从首次到达推到不变集密度

设 P 是任一完全不变集，其正整数全都至少为 $2^L$。按 [FloorLaw.law](../../External/FloorLaw.lean) 及其自然密度输入，令 d 为其密度。对奇 b 属于 P 且 $b<2^H$，永久最低点至少为 $2^L$。由 [MinDensity.joint](../../External/MinDensity.lean) 删去零自然密度例外，所删倒数质量为 $o(H)$，这是按二倍壳的 Cesàro 估计。对保留的 b，[MinDrift.close](../../External/MinDrift.lean) 给出首次达到最低点的奇步数
$$
 j\le (H\log 2+O(\sqrt{H\log H}))/D.
$$
对每个 j 同时用 (1)，原总倒数质量至多 $(H\log 2/D+o(H))U_L+o(H)$。另一方面，由 $P(2x)=P(x)$，奇来源计数的自然密度为 d/2，分部求和给倒数质量为 $dH\log 2/2+o(H)$。所以
$$
 \boxed{d\le 2U_L/D.} \tag{2}
$$
不必先证明每个永久最低点的密度存在。这里是纸笔常数。[ShellFloorDensity.total](../../External/ShellFloorDensity.lean) 直接按壳计数给 $d\le15U_L$。[ShellBadDensity.units 和 verified](../../External/ShellBadDensity.lean) 只需检查低处不被 3 整除的正奇点。有限时钟见 [ShellFloorBand](../../External/ShellFloorBand.lean) 和 [ShellFloorNarrow](../../External/ShellFloorNarrow.lean)。

## 3. 各个类的质量与最小成员联合可和

取 $P=\{b:c(b)\ge 2^L\}$。它完全不变，且 $b\ge c(b)$。写 $\lambda_G$ 为类密度，$c_G$ 为其最小正成员。由 (2) 及有限可加性
$$
 \sum_{c_G\ge 2^L}\lambda_G \le 2U_L/D .
$$
对第 h 壳的类最小值 c，有 $T^h c\ge c\ge2^h$，而同壳上 $T^h c\le 2\cdot 3^{O(c,h)}$，其中 O 为奇输入数。[ShellSharp.segment](../../External/ShellSharp.lean) 因此给出至多 $2r^h$ 个这样的 c。对 $0<p\le1,\ t\ge0$，按壳用凹性，
$$
 \sum_{2^h\le c_G<2^{h+1}}c_G^t\lambda_G^p
 \le 2^{(h+1)t}(2r^h)^{1-p}(2U_h/D)^p
 \ll_{p,t}(1+h)^{6p}2^{-(p-t-\nu)h}.
$$
因而
$$
 \boxed{\sum_G c_G^t\lambda_G^p<\infty\qquad(p-t>\nu).} \tag{3}
$$
例如可同时取 $p=19/20,\ t=1/100000$。同样可把高区 $c_G,\lambda_G$ 换成 $y,A_y$，用 (1) 即可。当 $p-t=\nu$ 时在求和项中除以 $(1+\log c_G)^{6p+1+\varepsilon}$ 仍可和。Lean 的固定指数版使用 [ShellClass.size](../../External/ShellClass.lean) 与 [ShellClass.interpolate](../../External/ShellClassMass.lean)。更精细的纸笔估计见[全前缀与临界熵](FLOOR_BALLOT.md)。

**已形式化的特例**　[ShellClass.summable](../../External/ShellClassSeries.lean) 给出 $p=19/20,\ t=0$ 时的可和性。每个 b 对应以 b 为最小成员的合流类，不是最小成员时质量为零。按壳上界为 $(Kh^6+4)(r/2^{19/20})^h$。此处 K 为该文件定义的固定常数。一般参数范围、临界修正和下节名次估计仍为纸笔推论。

## 4. 能排除哪种补偿

设 $\lambda_{(R)}$ 按所有类密度降序。小于 $2^L$ 的最小成员至多 $C r^L$ 个，取 L 使此数不超过 R/2 且 $r^L\asymp R$。前 R 项至少一半来自高区。于是
$$
 \lambda_{(R)}\ll(1+\log R)^6 R^{-1/\nu},\qquad
 \sum_{i>R}\lambda_{(i)}\ll(1+\log R)^6 R^{1-1/\nu}.
$$
若只有有限多个类，缺位补零。这些估计允许一个固定低根永久承担正质量。若最小反例为 m，只能取 $L=\lfloor\log_2 m\rfloor$，给出的上界为 $O((1+\log m)^6m^{-(1-\nu)})$。没有依据把 m 送到无穷，也没有证明这里的常数在已验证高度处有效。

若要从 (1) 得到矛盾，一个有效的检验是证明对每个固定 $y>1$ 且 $m(y)=y$，有 $\sum_{j\le n}F_{y,j}=o(n)$。由 (1) 先删高区，再对有限低区逐个用此式，配合第 2 节的时钟上界，反例密度即为零。[FloorLaw.lower_bound](../../External/FloorAtoms.lean) 排除非空零密度不变集。此检验仍未证明，它同时包含非平凡周期与逃逸。
