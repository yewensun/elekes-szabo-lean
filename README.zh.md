# Elekes–Szabó 问题中的 3/2 指数 · Lean 4 形式化

[English](README.md) · [完整包和源码包](https://github.com/yewensun/elekes-szabo-lean/releases/tag/v1.0.0)

**复核通过。** Lean 4.34.1 从空内核环境重放了 214,188 项声明，检查了 27 个定理，并将两份主证明与独立目标逐一比对。见[空环境复核记录](audit/verified.log)。

对应 2026 年 12 月 15 日的 [Elekes-Szabo.tex](reference/Elekes-Szabo.tex)。随包副本的 [SHA-256](audit/manuscript.sha256) 与原文件相同。

## 先看结论

[Manuscript.lean](external/Manuscript.lean) 中的 `ES.elekes_szabo` 使用三个偏导乘积非零的条件，以及原文的局部双全纯坐标定义。对任意正整数 $d,h$ 和任意 $\varepsilon>0$，存在只依赖这三个参数的 $c>0$。若 $F\in\mathbb C[x,y,z]$ 不可约、总次数不超过 $d$、三个偏导的乘积非零且曲面不是群型，那么对同一个次数不超过 $h$ 的数域中的三个有限集，若各自大小不超过 $N$，就有

$$
\#\{(a,b,c')\in A\times B\times C:F(a,b,c')=0\}
\le c N^{3/2+\varepsilon}.
$$

系数可以是任意复数。公式先选取常数，再量化曲面、数域和样本。整数版的常数只依赖 $d,\varepsilon$。二次曲面的下界排除了小于 $3/2$ 的指数。上界仍带任意正的 $\varepsilon$，没有声称端点上界。

| 要查的内容 | Lean 入口 |
| --- | --- |
| 只依赖 Mathlib 的独立目标 | [ExpectedNumberFieldBound、ExpectedIntegerBound](external/Expected.lean) |
| 数域及整数主定理 | [ES.numberFieldES、ES.integerES](external/Complete.lean) |
| 无界见证推论及平方和、平方差图 | [ES.unrestricted、ES.Square.rational_pairs_bound、ES.Square.integer_pairs_bound](external/Complete.lean) |
| 原文的解析条件、着色分量及几何泛纤维点数界 | [ES.elekes_szabo、ES.coloredComponents、ES.geometricRelativePoints](external/Manuscript.lean) |
| 反例与下界 | [ES.Sharp.surface、ES.Sharp.lower_bound、ES.Sharp.defeats_smaller_exponent](ES/Sharp.lean) |
| 主证明的组装 | [ES.Inputs.uniform、ES.Inputs.numberField](ES/Main.lean) 及 [ES.verifiedInputs](external/Complete.lean) |

[Statement.lean](ES/Statement.lean) 给出了公共谓词。数域用复数中含有理数的有限维中间域，次数用有理数上的向量空间维数。整数集通过自然嵌入计数。三个主结论无需调用者提供统一 Bombieri–Lang 或额外几何假设。

## 复核方法

建议先下载 [完整包](https://github.com/yewensun/elekes-szabo-lean/releases/download/v1.0.0/Elekes-Szabo-Lean4.zip) 并解压，在项目根目录运行下列命令。通过 Git 克隆或下载轻量源码包时，先把下文链接的算术证明导出保存到 `vendor/`。需要 Lean 4.34.1、Lake、Python 3、zstd、C 工具链和 SHA-256 命令。项目由 [lean-toolchain](lean-toolchain) 和 [lake-manifest.json](lake-manifest.json) 固定版本。Mathlib 提交为 `d13f23b723b8a846827a245b89c10fc7d3f11612`。首次在新机器上准备依赖时需能访问 Lake 软件包和 Mathlib 缓存。完整重放需为依赖库、解压后的证明和生成的模块预留磁盘与内存。算术证明解压后约 3.9 GB，生成的算术模块约 1.6 GB。

```sh
lake exe cache get
./verify.sh rebuild
```

- `./verify.sh rebuild` 从随包导出重新生成算术证明，编译几何与结论文件，运行声明、公理、模块和空环境复核。
- `./verify.sh` 做同样的终检，已有算术模块时复用该模块。末尾仍从空内核环境重放选定结论的全部依赖。
- `./verify.sh local` 只复核本地库。在这一层，[Main.lean](ES/Main.lean) 的五个输入显式保留。单独执行 `lake build ES` 也只构建这一层。
- 完整包的 `vendor/` 已含 project-04 的压缩证明。轻量源码包可用 `./verify.sh rebuild /absolute/path/to/UniformBombieriLangProved.solution.ndjson.zst` 指定同一份导出。源码包不附带编译产物。
- 已完成构建的工作目录可以直接运行 `./with-proof lean -R external external/Report.lean` 查看结论和公理。新文件可写 `import Manuscript`，再用 `./with-proof lean 文件名.lean` 检查。

[verify.sh](verify.sh) 按顺序执行各项检查。重放的可信基础是 Lean 内核。数域和整数两项证明还会被直接用作 [独立陈述](external/Expected.lean) 的证明项，在没有预导入 Mathlib 或 project-04 的空环境中核对类型。检查范围是 [Recheck.lean](external/Recheck.lean) 列出的 27 个定理、两项独立目标及递归依赖。公理白名单只有 `propext`、`Classical.choice` 和 `Quot.sound`。在另一份空白构建目录中，复用相同版本的软件包缓存和已重放的算术模块，[本地库](audit/clean-build.log)、[几何模块](audit/clean-geometry.log)与[最终结论](audit/clean-endpoints.log)也都从源码重新编译通过。

本地库的所有声明另由 [Audit.lean](Audit.lean) 扫描，共检查了 152 个模块内的 2,044 项声明，其中有 1,539 项定理声明，包含 Lean 自动生成的项。

如需核对文件是否完整，解压后运行 `shasum -a 256 -c MANIFEST.sha256`。两种包共享同一份源码清单，压缩算术证明的指纹由 [重放脚本](external/replay.sh) 单独检查。

## 逐节对照

| 原稿 | 已检查内容与代码 |
| --- | --- |
| 定义 1.1、定理 1.2，行 78–116 | [双全纯坐标](ES/Biholomorphic.lean) 证明开邻域上的全纯逆与局部导数非零的表述等价。允许用一族多项式定义真例外集。两个主定理见 [Complete](external/Complete.lean)。 |
| 第 1 节下界，行 118–137 | [Sharp](ES/Sharp.lean) 对 $z=x+(x-y)^2$ 证明不可约、非群型，并构造互异整数三元组。对于每个 $N\ge2$，计数至少是 $N^{3/2}/6$。 |
| 引理 2.1，行 202–221 | [sampling_chains](ES/WalkSampling.lean) 构造一个离散概率分布，同时证明原稿的两条概率界，允许重复顶点。主证明使用 [many_walks](ES/Walk.lean) 和 [graph_bound_at](ES/Counting.lean) 直接计数。 |
| 命题 3.1，行 294–299 | [oriented_power_cover](ES/CutsOrient.lean) 处理任意方向、互异的四个边界值及逐边指数。证明坐标环是整环、有限自由、秩与分式域次数为指数乘积、维数为 $2L$、根坐标雅可比独立及函数域一般型。见 [Kummer 论证](ES/CutsKummer.lean)、[最大权树](ES/Tree.lean) 和 [二重典范形式](ES/RegularTree.lean)。 |
| 引理 4.1，行 419–436 | [MixedIndex](ES/MixedIndex.lean) 给出平面限制赋值的分歧指数。允许第三坐标有极点。[CurvatureCriterion](ES/CurvatureCriterion.lean) 与 [MixedGlobal](ES/MixedGlobal.lean) 用隐式斜率的对数导数和极点证明无混合分歧推出群型。 |
| 第 5 节，行 516–638 | [SheetColors](ES/SheetColors.lean) 和 [RootChoice](ES/RootChoice.lean) 将相容的轴提升化为至多 $\deg_z F$ 个根标号。[Coloring](ES/Coloring.lean) 给出原坐标上的着色。[SheetGeneric](ES/SheetGeneric.lean) 证明所选理想为边方程理想的极小素理想。[SheetClosure](ES/SheetClosure.lean) 处理顶点有代数依赖的特化。 |
| 命题 6.1，行 641–746 | [SheetTransfer](ES/SheetTransfer.lean) 在分歧处取局部参数、作 Taylor 代入并构造 Laurent 级数嵌入。[EverySheet](ES/EverySheet.lean) 处理任意相容标记及扩张常数后的分量。[coloredComponents](external/Manuscript.lean) 将实际着色与同一分量的一般型合并。 |
| 算术输入 7.1，行 755–767 | [arithmeticCover](external/Complete.lean) 使用复数域、空超越集和数域次数上界。覆盖数量和定义方程次数由同一整数控制。[RelativeStatement](ES/RelativeStatement.lean) 给出原稿中的 Ackermann 界。 |
| 引理 7.2、命题 7.3，行 819–869 | [restrictGT](external/Geometry.lean)、[Family.moving](ES/Family.lean) 和 [相对点数界](ES/RelativeStatement.lean) 给出单个真闭例外集，对所有参数和数域同时有效。[GeometricRelative](ES/GeometricRelative.lean) 证明几何泛纤维表述与泛函数域表述之间的转换。 |
| 第 8 节，行 930–1056 | [GenericSurface](ES/GenericSurface.lean) 和 [GenericComplex](ES/GenericComplex.lean) 处理变化的复系数。[UniformChain](ES/UniformChain.lean) 给出统一的有限覆盖与例外次数。[Fiber](ES/Fiber.lean) 处理恒等消失的竖直纤维。[GenericReduction](ES/GenericReduction.lean) 和 [Main](ES/Main.lean) 完成变量置换与统一估计。 |
| 推论 8.1 及末例，行 1058–1085 | [unrestricted](external/Complete.lean) 允许任意 $z\in K$。对 $z^2=x-y$，[Square](ES/Square.lean) 同时验证群型和混合分歧。[SquareBound](ES/SquareBound.lean) 还给出从幂方程直接计数的第二条证明。 |

## 与手稿证明方式的差异

**一般型。** 采用 [UniformBombieriLang.BirationalTypes.GeneralType](Statements/UniformBombieriLang.lean) 的双有理函数域定义。证据包括有限生成、超越基、对偶导子以及在每个相关离散赋值环上的多重典范正则性。第 3 节直接验证二重典范形式及其坐标倍数。几何分量通过基域代数闭包与泛函数域在公共域中的合成域来表示。项目没有单独构造光滑射影消解，也没有另证该定义与概形论中所有一般型表述的等价性。

**分量与着色。** 第 4–6 节使用赋值、线性无交、共享轴上的代数函数以及幂级数特化。原文用有限 étale 覆盖、惯性群及轨道描述同一问题。这里直接证明原坐标中单色配置满足同一极小素理想，且该分量支配顶点空间。没有为原稿的每个辅助覆盖构造概形或给出逐个轨道的同构字典。

**统一性。** 第 5 节的次数着色结论已单独证明。主定理对变化的曲面使用另一种有限覆盖，按两个端点的有限提升索引划分，允许有重叠。该覆盖的大小与次数界在数域和样本选取之前固定。算术计数只涉及原顶点与边坐标，辅助提升无需属于输入数域。

## 算术来源与复核记录

统一 Bombieri–Lang 使用原稿所引 Levent Alpöge、Anonymous 与 Claude 的 [project-04 证明导出](https://math.mit.edu/~drew/alpoge-anon-claude/exports/project-04/UniformBombieriLangProved.solution.ndjson.zst)。声明文件已和该项目源文件逐字节比较。复核对照 [SHA-256](audit/export.sha256)。公开日志中的本机绝对路径已简化。[Replay.lean](external/Replay.lean) 拒绝额外公理及 unsafe、partial 声明，重放新的声明，并检查目标的类型确为 `UniformBombieriLang.Statement`。导出包含 212,270 项声明，其中 83,890 项需在已加载的 Mathlib 和原始声明之上新增。

[ER](ER) 中的辅助引理及部分复核代码取自[Elekes–Rónyai 配套项目](https://github.com/yewensun/elekes-ronyai-lean)。其中 13 个 ER 源文件与配套项目同名文件逐字节相同，DescendGT 单独列出下降命题。几何模块 GeoUltra、GeoIdeal、GeoLift、GeoLimit、GeoSpecial 从 project-04 的 M85983、M05427、M87987、M57379、M68301 改编，包含推广到任意超滤子指标集的部分。[Geometry](external/Geometry.lean)、[Descent](external/Descent.lean) 和 [Limit](external/Limit.lean) 将这些结果接到本项目。导出读取器 [ReadProof.lean](vendor/ReadProof.lean) 来自 Lean 4.36.0，随附[许可证](vendor/LICENSE)，实际编译与证明检查统一使用 Lean 4.34.1。

- [原稿指纹](audit/manuscript.sha256) · [源文件检查](audit/source.log) · [本地声明及依赖](audit/check.log)
- [算术重放](audit/replay.log) · [几何模块](audit/geometry-final.log) · [主定理类型](audit/endpoints.log)
- [本地模块复核](audit/kernel-local.log) · [外部模块复核](audit/kernel-external.log) · [全新构建目录下的重建记录](audit/clean-build.log)
- [最终公理报告](audit/report.log) · [空环境内核复核](audit/verified.log)
