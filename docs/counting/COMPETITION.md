# 竞争词计数的 Lean 接口

对应《AC_预算递推与等时汇合的双重计数》第 1 节。[源码](../../Proofs/Competition.lean) 复用 CrossScale.run、Clock24.odds 以及 OddCharge.bill。所有求和只计自然数，bill 的上界不包含在内。

## 计数对象

exactCount Y n a t 在 n>0 时枚举奇数源 y<Y，要求恰走 t 个快捷步到 a，且前 t 个输入中恰有 n 个奇数。切点 a 可以是偶数。n=0 按空词约定只在 t=0 返回 1。budget Y n a L 对时间 0 到 L 累加。sourceBound 与 stable 给出充分的截断条件 Y>2^L a。计算时直接枚举会很慢。

- lastExponent 把预算按末指数 f=i+1 展开。分支条件是 2^i a 模 3 余 2，等价于 2^f a 模 3 余 1。包含到 L 为止的零贡献项。budgetStep 是一步递推。
- rivals k a p z E d 对应总时钟 d+E、总奇步 k、目标 a，并要求时钟 d+p 处不等于 z。对主干取 p=E_{k-1}，z=x_{k-1}，E=E_k。excludeLast 证明去掉同末段源后的精确差，要求末段从奇数 z 经恰一个奇输入到 a。
- doubleCount 按切点 b 和奇步数 s=i+1 重排。full 选取 B=2^E a+1 和 Y=2^d B+1，右侧每格可单独用 2^d b+1 截断。difference 给出预算差。accumulate 累加 d=1 到 L。
- short 在 e=1 或 2 时把竞争计数变成目标 4a 的精确计数。shortBudget 证明 E≥2 的累计差式。firstBudget 单独处理 E=1，避免自然数减法将负预算误作零预算。

范围限于快捷步时钟编码。指数列表的对应关系见下节。未单独定义以最大二进制赋值为步长的加速映射 U。Competition 模块的相对成本 d 为自然数，整数成本见下文。无限加权级数、同步源稀疏界与排除发散仍在范围外。

## 指数词与时钟双射

[WordClock](../../Proofs/WordClock.lean) 位于 Competition.WordClock 命名空间。固定奇输入次数 n、目标 a 和快捷步数 t。Sources 表示运行 t 步到 a 且含 n 个奇输入的源，正时钟要求起点奇。Words 为长度 n、和 t 的正指数列表，按时间正序排列。valid 从 a 逆推，逐项要求指数 e 为正且 2^e z 模 3 余 1，逆像为 (2^e z−1)/3。

toWord 与 toSource 由 leftInverse、rightInverse 证明互逆。bijection 显式给出单射和满射。空词允许偶数目标，零步源只能为目标自身。末段可以在偶数处切开，例如从 3 走两步到 8 编码为 [1,1]，走五步到 1 为 [1,4]。

对 n=k+1，members、nodup、cardinality 和 complete 证明 enumerate 的结果恰好列出相应词，无重复且长度等于 exactCount。取排他上界 2^t*a+1 即覆盖全部合法词。零次奇输入的计数遵循原有空词约定。


## 整数成本与时钟截断

[SignedBudget](../../Proofs/SignedBudget.lean) 令总时长为 p+e+d。相对成本 d 和累计上限 L 可以为负，绝对时钟为负时计数为零。总时长不足 e 时不能扣掉同末段源。signedDifference 要求 z 为奇数且 z<Y，从 z 经 e 步到 a 并恰有一次奇输入。numerator 的上限为自然数，负成本已计入，公分母为 2^L。无限级数和与最大赋值加速轨道的完全对应尚未建立。

[ClockTransfer](../../Proofs/ClockTransfer.lean) 的 atom 是截断分子，绝对时钟截断为 D 时公分母为 2^D。cutMass 比较 D+v 与 D 两种截断，不能直接把分子等式当成等分母等式。[FreshMass](../../Proofs/FreshMass.lean) 还要求平移 v 严格早于首次时刻 t。更多限制见[语义审计](../audits/AUDIT_SEMANTICS.md)。
