# Q23 Lean 证明源码

Q23 主定理验收通过。原入口文件与原交接包逐字节一致，独立验收文件重新明确写出原定理的结论并引用 ProjMain；所有列出的目标只依赖 Lean 的标准公理 propext、Classical.choice、Quot.sound。

- 原主定理入口：`src/ProjMain.lean` 的 `Q23.quenched_connective_constant`。
- 独立验收：`src/Q23ReleaseAcceptance.lean`。`audit/REMAINING_LEAVES.md` 是最初 21 项清单，状态栏历史，不能当成最终状态；最新以 release audit 为准。
- 原来拆出来的 `finite_alternating_crossing` 不成立，反例见 `src/RepairHarrisAlternatingCounterexample.lean`。修正为把原／对偶出口放在同一个几何边界上的证明；原主定理和临界结论不变。快照保留历史源码，验收只针对实际指定声明的传递依赖，同一模块中未被调用的历史声明不算已证明。
- 最后一条真实路径应用的逐段原文对照见 `audit/RepairCombedDiskFidelity.md`。原稿在 `manuscript/`。

## 复验（源码包，不附缓存）
固定 Lean `v4.32.0`，Mathlib commit `81a5d257c8e410db227a6665ed08f64fea08e997`；依赖锁见 `lake-manifest.json`。将原交接包的 `environment/lean-dependencies-sources.tar.gz` 解到本项目顶层，以复用原来的 `.lake/packages/`；也可准备同一 Mathlib commit 及锁定依赖。
检查 `sha256sum -c SHA256SUMS`（macOS 可用 `shasum -a 256 -c SHA256SUMS`），然后构建指定源目标 `lake build +Q23ReleaseAcceptance`，不要把无关的草稿模块当成验收目标。包中验收日志来自固定工具链直接重编 Lean 模块，不把缓存本身当作证明；`audit/used-compile.py` 留存验收环境的底层命令。
