# 有限置换群的积和式支配

从原稿的匹配和判据可以推出一个所有阶数都适用的点态不等式。设 $A=(a_{ij})$ 是有限阶复 Hermitian 半正定矩阵，$\sigma$ 是行列指标上的任意置换。记
$$
s(\sigma)=\#\{i:\sigma i\ne i\},\quad
a_\sigma(A)=\prod_i a_{i,\sigma i},\quad h(A)=\prod_i a_{ii}.
$$
则
$$
\boxed{\operatorname{per} A\ \ge\ h(A)+\bigl(2^{s(\sigma)/2}-1\bigr)|a_\sigma(A)|.}
$$
每个偶数支撑大小都能取等。以 $r$ 个二阶全一矩阵为对角块，令 $\sigma$ 交换每块的两个指标，则 $s=2r$、$h(A)=|a_\sigma(A)|=1$、$\operatorname{per}A=2^r$。Lean 另给出了二阶实例的具体 Gram 矩阵证书。

### 形式化范围

本项目使用 Lean 4.19.0 和 Mathlib v4.19.0。一般矩阵主定理保留一个具名数学前提 $\texttt{PrincipalSplitBound}$。对任意不交指标集 $S,T$，它要求
$$
\operatorname{per}A[S]\,\operatorname{per}A[T]\le \operatorname{per}A[S\cup T].
$$
这是 Lieb 已证明的两块主积和式不等式，直接应用于半正定主子矩阵 $A[S\cup T]$ 即可。本文的纸面结论据此适用于所有半正定矩阵。Lean 检查的是从这一引理到下列结论的完整推导，文件中把它作为参数传递。三阶局部定理仅需半正定和单位对角。Lean 用积和式的实部表达实数不等式。[Lieb 原文](https://doi.org/10.1512/iumj.1967.16.16008) · [Đoković 的证明](https://doi.org/10.1017/S0017089500000525)

## 群作用结论

设有限群 $G$ 忠实地作用在指标集上，$\chi$ 是任一非零有限维复表示的特征标。对表中的每种作用以及在同一指标集上作用的任意子群，均有
$$
\left|\frac{1}{\chi(1)}\sum_{g\in G}\chi(g)\,a_g(A)\right|
\le \operatorname{per} A .
$$

| 作用 | 已证明的范围 |
| --- | --- |
| 自由作用，即每个非单位元都没有不动点 | 任意非空有限指标集。包括每个有限群在自身上的左正则作用 |
| 素数阶子群 | 任意素数阶，在任意次数中的忠实置换作用，可有公共不动点 |
| 二面体群 $D_{2n}$ 的多边形顶点作用 | $n\ge9$，群阶为 $2n$ |
| 仿射群 $\mathrm{AGL}(1,q)$ 的仿射直线作用 | 每个素数幂 $q\ge19$，作用次数为 $q$ |
| 射影群 $\mathrm{PGL}(2,q)$ 的射影直线作用 | 每个素数幂 $q\ge31$，作用次数为 $q+1$ |

五阶的 $C_5$ 由素数阶定理一次覆盖全部五个不可约特征标。四个非单位元的循环因子都为 6，故强化后的倒数和是 $4/5$，原匹配判据为 $4/3$。在 $F_{20}=\mathrm{AGL}(1,5)$ 中，还构造了五点函数空间模常值函数所得的四维表示。其特征标为 $\#\mathrm{Fix}(g)-1$，在单位元、四个非零平移和其余十五个群元素上分别取 $4,-1,0$。因而 $|F_{20}|^{-1}\sum_g|\chi(g)|^2=(16+4)/20=1$，由通常的特征标内积判据可知它不可约。Lean 验证了实际表示、维数、迹公式、该平方和以及对应矩阵函数的支配不等式。原稿中其余五阶情形的矩阵归约和完整的 78 项汇总仍待形式化。

## 单置换估计

将每个非平凡循环 $C$ 的长度记为 $\ell$，定义
$$
W(\ell)=
\begin{cases}
2^{\ell/2},&\ell\text{ 为偶数},\\
5,&\ell=3,\\
3\cdot2^{(\ell-3)/2},&\ell\ge5\text{ 为奇数},
\end{cases}
\qquad B(\sigma)=\prod_C W(|C|).
$$
实际证明的系数为 $B(\sigma)-1$。由于 $W(\ell)^2\ge2^\ell$，它给出首页的支撑大小估计。

1. **单位对角化。** 若某个对角元为零，半正定性迫使相应行列为零，所有置换单项和积和式均为零。其余情形以 $a_{ii}^{-1/2}$ 作正对角合同，置换单项、对角积和积和式获得同一缩放因子。下文令 $a_{ii}=1$，因而 $|a_{ij}|\le1$。
2. **二点与三点主块。** 二点主块的积和式为 $1+|a_{ij}|^2$。对单位对角的三阶主块，写 $p=\operatorname{per}A_3$，三个边模为 $x,y,z$，令 $S=x^2+y^2+z^2$。展开积和式并利用 $\det A_3\ge0$，得到 $p-1\ge\max(S-2xyz,\,2S-1)$。这给出闭合三角界 $p\ge1+4xyz$。证明可用 $2xy\le x^2+y^2$ 并按 $S\le3/4$ 分情形。若 $S\le3/4$，则 $S-6xyz\ge S(1-3z)+3z^3$，其右侧在 $z\le1/3$ 时非负，在 $z\ge1/3$ 时至少为 $3(z-1/2)^2(z+1)$。若 $S\ge3/4$，则 $2S-1-4xyz\ge2(z-1/2)^2(z+1)$。非对角元全为 $-1/2$ 的相关矩阵取等。
3. **三点路径。** 令 $t=xy$。上面的两个估计分别给出 $p-1\ge2t-t^2$ 和 $p-1\ge4t-1$。当 $t\le1/2$，有 $2t-t^2\ge3t/2$ 且 $\sqrt t\le3/4$。当 $1/2\le t\le1$，有 $4t-1\ge2t$。因此 $p\ge1+2t\sqrt t$。
4. **在循环上选块。** 偶循环有两组交错配对，至少一组的边模平方乘积达到整圈的边模乘积。对长度 $2k+3$ 的奇循环，依次轮换一条三点路径及剩余的 $k$ 个二点块。每种轮换给出路径权 $t\sqrt t$ 乘上配对边的模平方。将全部 $2k+3$ 种轮换的权重相乘，每条边从路径取得总指数 $3$，从配对取得总指数 $2k$。因此至少一种轮换的权重达到整圈的模乘积。该论证也覆盖零边权。
5. **组合主块。** 两块的因子 $a,b\ge1$ 和权重 $u,v\in[0,1]$ 满足
   $$
   (1+(a-1)u)(1+(b-1)v)-1-(ab-1)uv
   =(a-1)u(1-v)+(b-1)v(1-u)\ge0.
   $$
   归纳应用这个恒等式及 Lieb 分块不等式，先组合一个循环内的主块，再组合不交循环，即得
   $$
   \operatorname{per} A\ge h(A)+(B(\sigma)-1)|a_\sigma(A)|.
   $$

## 从单项到特征标

对忠实作用，任意 $g\ne1$ 都有 $B(g)>1$。若
$$
S_G=\sum_{g\ne1}\frac{1}{B(g)-1}\le1,
$$
就能将单项界求和。有限群的每个表示矩阵的特征值都是单位根，故 $|\chi(g)|\le\chi(1)$。在单位对角情形，归一化矩阵函数的模至多为 $1+\sum_{g\ne1}|a_g(A)|$，后者至多为 $\operatorname{per} A$。限制到子群仅会丢掉若干非负求和项。

有两种直接检查 $S_G\le1$ 的方法。

- $B(g)\ge s(g)$。逐个循环有 $W(\ell)\ge\ell$，且对至少为 2 的整数 $a,b$ 有 $a+b\le ab$。因此若每个非单位元移动至少 $|G|$ 个点，就有 $S_G\le1$。对于自由作用，任取一点的轨道已有 $|G|$ 个点。对于忠实的素数阶群，每个非单位元至少含一个与群阶等长的循环。
- $B(g)^2\ge2^{s(g)}$。因此若每个 $g\ne1$ 满足 $|G|^2\le2^{s(g)}$，同样有 $S_G\le1$。仿射直线上的非单位元最多固定一点，射影直线上的非单位元最多固定两点。二面体作用中旋转和反射可分别估计。项目内的自然数归纳和有限次支撑计算给出上表阈值。

下表列出强化判据的相邻边界。$D_{2n}$ 的参数是顶点数 $n$，其余两行是域的大小 $q$。数值由精确有理数计算后舍入。

| 作用 | 前一可选参数的 $S_G$ | 从此覆盖全部可选参数 |
| --- | --- | --- |
| $D_{2n}$ | $n=8$，$137/105$ | $n=9$，$6253/7130$ |
| $\mathrm{AGL}(1,q)$ | $q=17$，$399/383$ | $q=19$，约 $0.558799047$ |
| $\mathrm{PGL}(2,q)$ | $q=29$，约 $1.026504992$ | $q=31$，约 $0.616816465$ |

这些是上述倒数和判据的连续阈值。判据值超过 1 的小参数还可以用其他论证研究。例子 $C_3\times C_3$ 的正则作用中，八个非单位元各含三个三循环。原判据为 $8/(2^3-1)=8/7$，强化后为 $8/(5^3-1)=2/31$。这两个精确值均已由 Lean 验证。

## 云盘更新（2026-11-27）

[PermanentalDominanceN5.lean](drafts/PermanentalDominanceN5.lean) 原样收录最新云盘原稿。第 12 节新增五条 AGL 局部引理，涉及 `p = 11, 13, 17` 的有理数界和 `p = 7` 所用的三点块不等式。将第 12 节单独提取后，五条引理均通过 Lean 4.19.0 检查。整份原稿的早期段落仍有编译错误，原稿独立于默认构建与项目公理审计。

## AGL(1,8) 与 AGL(1,9) 区间计算

[验证程序](verification/verify_agl8_agl9.cpp) 原样保留提交的 C++ 源码。可用以下命令复现程序输出。

```sh
g++ -std=c++17 -O2 -frounding-math -ffp-contract=off -fno-builtin-pow verification/verify_agl8_agl9.cpp -o /tmp/verify-agl8-agl9
/tmp/verify-agl8-agl9
```

一次运行中，两组的 `unresolved` 均为 0，报告的 `max_UB` 分别为 0.989289 与 0.989993。这段计算独立于 Lean 项目。其结论还依赖所用矩阵归约、初始区间的覆盖与浮点上界的有效性，尤其是 `pow` 的误差假设。

## 复现

项目固定 Mathlib 提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。在项目目录中运行以下命令。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python enumerate_boundaries.py
```

- `PermanentalDominanceExtensions.lean` 给出齐次点态界、特征标判据、自由作用、素数阶子群和三个无限族的主定理。
- `PDMatchingTriangle.lean`、`PDMatchingRotations.lean` 和 `PDMatchingOddCycles.lean` 给出三阶局部不等式、取等矩阵和奇循环选块证明。
- `PDMatchingF20.lean` 给出五阶仿射群的实际四维表示及其支配定理。
- `PermanentalDominanceN5RevisionChecked.lean` 保留上轮验证过的 27 条命题。原附件的 SHA-256 为 `EB860C2D15413BD1BC92BBAE7417F45A7AF76FA9D75EA6F4E517E84A9A09E8B0`。
- `Audit.lean` 从内核环境收集项目内定理声明的传递公理依赖。允许的基础公理为 `propext`、`Classical.choice` 和 `Quot.sound`。已知矩阵定理的显式参数可在源码的类型上检查。
- `enumerate_boundaries.py` 用 Python 标准库枚举实际置换，并按群元素的循环分类独立复算，比较完整的循环分拆频数。构建、公理审计及精确边界数值保存在 `verification/`。

## 最新手稿（2026-11-27）

- [v23 手稿 PDF](manuscripts/lieb_permanental_dominance_n5_v23_full_2trans.pdf) 与 [TeX 源码](manuscripts/lieb_permanental_dominance_n5_v23_full_2trans.tex) 收录全素数幂仿射群及二重传递群的研究进展。正文结论按手稿注明的证明与核验范围理解。
- [v22 手稿 PDF](manuscripts/lieb_permanental_dominance_n5_22p.pdf)、[中间 PDF 版本](manuscripts/lieb_permanental_dominance_n5_latest.pdf) 及 [较早长稿](manuscripts/lieb_permanental_dominance_n5.pdf) 保留各版本的推导。v22 与较早长稿的 TeX 源码位于同一目录。
- [AGL(1,7) 区间核验源程序](verification/verify_agl7_rigorous.cpp) 对应手稿的有限阶核验。仓库 Lean 的形式化范围见上文。

复跑 AGL(1,7) 验证程序时，共认证 283,158 个子区间，未决区间为 0。复跑命令如下。

```sh
g++ -std=c++17 -O2 -frounding-math -ffp-contract=off -fno-builtin-pow verification/verify_agl7_rigorous.cpp -o /tmp/verify-agl7
/tmp/verify-agl7
```
