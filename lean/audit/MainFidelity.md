# Q23 主定理原文对照

原稿 `q23_proof.tex:63–88`；Lean 原声明 `src/ProjMain.lean`，具体定义在 `src/Defs.lean`。

| 原文 | Lean |
|---|---|
| 任意固定 p ∈ (1/2,1) 的二维最近邻独立边渗流 | p 的两个严格不等式；`percolationMeasure p` 是格点无向边索引的一阶 Bernoulli 测度的乘积，不对存在无限簇作条件化 |
| 存在只依赖 p 的确定 μ(p) ∈ [1,3] | `∃ μ : ℝ, μ ∈ Set.Icc 1 3` 写在几乎处处量词外 |
| 一个概率一事件内同时对无限开放簇中的每个起点成立 | `∀ᵐ ω ∂percolationMeasure p, ∀ v, inInfiniteCluster ω v → ...`；一个事件同时覆盖所有起点，并未要求对所有 p 用同一事件 |
| 恰好 n 步开放自避路数的普通对数极限和 n 次方根极限 | `sigma ω v n`，`hardLogRate` 与 `hardRootRate`，两条 `Tendsto ... atTop`；既不是 limsup，也不是环境平均 |
| p=1 是确定格上经典结论 | 原 Lean 主声明只覆盖严格区间，本包不把确定端点另算作新获验证的定理 |

原始 Lean `ProjMain.lean` 未修改，逐字节比较见旁边的记录。此对照说明笔记与 Lean 所证命题的对应；Lean 验证的是正式陈述、证明和实际传递依赖。
