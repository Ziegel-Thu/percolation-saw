# 当前主定理依赖中的 21 条直接待证声明

来源：`lean_new/docs/continuation-20261201/proof-audit.json` 中 `Q23.quenched_connective_constant` 的 `direct_sorry_declarations`。该审计实际遍历 2929 条项目声明，主目标依赖中发现 21 条直接含 `sorry` 的声明。

**重要解释：** 这里的“叶子”是当前审计依赖图中直接持有 `sorry` 的节点，不等于每条都已是不可再分的数学原子引理。难点仍应按“写精确子陈述 → 编译父组合 → 再分派证明”继续拆。每项下面只列审计器给出的一条 `one_dependency_path`，它是存在性路径，不是所有可能依赖路径的完整 DAG。

| 类别 | 数量 |
|---|---:|
| 渗流 / Harris 基础 | 4 |
| 环带梳理 | 6 |
| 圆盘几何 | 6 |
| 正规化 | 2 |
| 局部供应 / 应用 | 3 |
| **合计** | **21** |

## 渗流 / Harris 基础（4）

### 1. `Q23.RepairPercolation.dual_obstruction_of_finite_cover`

- Lean 模块：`RepairDuality`
- 源码：`lean_new/src/RepairDuality.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.coolingLimit_ae → Q23.origin_infiniteCluster_measure_ne_zero → Q23.RepairPercolation.supercritical_box_failure_decay → Q23.RepairPercolation.box_failure_bound_of_dual_decay → Q23.RepairPercolation.finite_cluster_dual_obstruction → Q23.RepairPercolation.dual_obstruction_of_finite_cover
```

### 2. `Q23.RepairPercolation.Harris.finite_alternating_crossing`

- Lean 模块：`RepairHarrisGeometryCrossing`
- 源码：`lean_new/src/RepairHarrisGeometryCrossing.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.coolingLimit_ae → Q23.origin_infiniteCluster_measure_ne_zero → Q23.RepairPercolation.supercritical_box_failure_decay → Q23.RepairPercolation.closedDual_subcritical_decay → Q23.RepairPercolation.ordinary_subcritical_decay → Q23.RepairPercolation.square_lattice_finite_size_certificate → Q23.RepairPercolation.square_subhalf_no_infinite → Q23.RepairPercolation.square_half_no_infinite → Q23.RepairPercolation.Harris.half_no_coexistence_of_unique → Q23.RepairPercolation.Harris.zhangEvent_excludes_two_unique → Q23.RepairPercolation.Harris.finite_alternating_crossing
```

### 3. `Q23.RepairPercolation.Harris.trifurcation_count_boundary_bound`

- Lean 模块：`RepairHarrisUniqueTrifurcation`
- 源码：`lean_new/src/RepairHarrisUniqueTrifurcation.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.coolingLimit_ae → Q23.origin_infiniteCluster_measure_ne_zero → Q23.RepairPercolation.supercritical_box_failure_decay → Q23.RepairPercolation.closedDual_subcritical_decay → Q23.RepairPercolation.ordinary_subcritical_decay → Q23.RepairPercolation.square_lattice_finite_size_certificate → Q23.RepairPercolation.square_subhalf_no_infinite → Q23.RepairPercolation.square_half_no_infinite → Q23.RepairPercolation.Harris.unique_infinite_ae → Q23.RepairPercolation.Harris.count_top_impossible → Q23.RepairPercolation.Harris.trifurcation_null → Q23.RepairPercolation.Harris.trifurcation_density_bound → Q23.RepairPercolation.Harris.trifurcation_count_boundary_bound
```

### 4. `Q23.RepairPercolation.Harris.three_exterior_finite_surgery`

- Lean 模块：`RepairHarrisUniqueSurgery`
- 源码：`lean_new/src/RepairHarrisUniqueSurgery.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.coolingLimit_ae → Q23.origin_infiniteCluster_measure_ne_zero → Q23.RepairPercolation.supercritical_box_failure_decay → Q23.RepairPercolation.closedDual_subcritical_decay → Q23.RepairPercolation.ordinary_subcritical_decay → Q23.RepairPercolation.square_lattice_finite_size_certificate → Q23.RepairPercolation.square_subhalf_no_infinite → Q23.RepairPercolation.square_half_no_infinite → Q23.RepairPercolation.Harris.unique_infinite_ae → Q23.RepairPercolation.Harris.count_top_impossible → Q23.RepairPercolation.Harris.trifurcation_positive_of_three_exterior → Q23.RepairPercolation.Harris.three_exterior_finite_surgery
```

## 环带梳理（6）

### 1. `Q23.Repair.annular_bounded_river_cut_of_disk`

- Lean 模块：`RepairCombingCut`
- 源码：`lean_new/src/RepairCombingCut.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_annulus_combing_of_disk → Q23.Repair.annular_bounded_river_cut_of_disk
```

### 2. `Q23.Repair.annular_straighten_positive_rivers`

- Lean 模块：`RepairCombingRoute`
- 源码：`lean_new/src/RepairCombingRoute.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_annulus_combing_of_disk → Q23.Repair.annular_straighten_bounded_rivers → Q23.Repair.annular_straighten_positive_rivers
```

### 3. `Q23.Repair.CombingSwitch.contract_frame`

- Lean 模块：`RepairCombingSwitchContract`
- 源码：`lean_new/src/RepairCombingSwitchContract.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_annulus_combing_of_disk → Q23.Repair.annular_reduce_straightened_rails → Q23.Repair.annular_three_rail_switch → Q23.Repair.annular_switch_normalize → Q23.Repair.CombingSwitch.annular_switch_normalize_from_frame → Q23.Repair.CombingSwitch.contract_frame
```

### 4. `Q23.Repair.CombingSwitch.annular_switch_exterior_trace`

- Lean 模块：`RepairCombingSwitchFrame`
- 源码：`lean_new/src/RepairCombingSwitchFrame.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_annulus_combing_of_disk → Q23.Repair.annular_reduce_straightened_rails → Q23.Repair.annular_three_rail_switch → Q23.Repair.annular_switch_normalize → Q23.Repair.CombingSwitch.annular_switch_normalize_from_frame → Q23.Repair.CombingSwitch.annular_switch_frame_traces → Q23.Repair.CombingSwitch.annular_switch_exterior_trace
```

### 5. `Q23.Repair.CombingSwitch.annular_switch_frame`

- Lean 模块：`RepairCombingSwitchFrame`
- 源码：`lean_new/src/RepairCombingSwitchFrame.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_annulus_combing_of_disk → Q23.Repair.annular_reduce_straightened_rails → Q23.Repair.annular_three_rail_switch → Q23.Repair.annular_switch_normalize → Q23.Repair.CombingSwitch.annular_switch_normalize_from_frame → Q23.Repair.CombingSwitch.annular_switch_frame
```

### 6. `Q23.Repair.CombingSwitch.annular_switch_vertical_traces`

- Lean 模块：`RepairCombingSwitchFrame`
- 源码：`lean_new/src/RepairCombingSwitchFrame.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_annulus_combing_of_disk → Q23.Repair.annular_reduce_straightened_rails → Q23.Repair.annular_three_rail_switch → Q23.Repair.annular_switch_normalize → Q23.Repair.CombingSwitch.annular_switch_normalize_from_frame → Q23.Repair.CombingSwitch.annular_switch_frame_traces → Q23.Repair.CombingSwitch.annular_switch_vertical_traces
```

## 圆盘几何（6）

### 1. `Q23.Repair.convex_linkage`

- Lean 模块：`RepairDisk`
- 源码：`lean_new/src/RepairDisk.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_disk_irrelevance → Q23.Repair.convex_linkage
```

### 2. `Q23.Repair.dry_well_ordinary_side_nonempty`

- Lean 模块：`RepairDisk`
- 源码：`lean_new/src/RepairDisk.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_disk_irrelevance → Q23.Repair.dry_well_depth_bound → Q23.Repair.dry_well_generation_bound → Q23.Repair.dry_well_geometry_growth_inputs → Q23.Repair.dry_well_side_structure → Q23.Repair.dry_well_ordinary_side_nonempty
```

### 3. `Q23.Repair.dry_well_ordinary_sides_laminar`

- Lean 模块：`RepairDisk`
- 源码：`lean_new/src/RepairDisk.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_disk_irrelevance → Q23.Repair.dry_well_depth_bound → Q23.Repair.dry_well_generation_bound → Q23.Repair.dry_well_geometry_growth_inputs → Q23.Repair.dry_well_side_structure → Q23.Repair.dry_well_ordinary_sides_laminar
```

### 4. `Q23.Repair.dry_well_preparation_of_convex`

- Lean 模块：`RepairDisk`
- 源码：`lean_new/src/RepairDisk.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_disk_irrelevance → Q23.Repair.dry_well_preparation_of_convex
```

### 5. `Q23.Repair.dry_well_side_level_strict`

- Lean 模块：`RepairDisk`
- 源码：`lean_new/src/RepairDisk.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_disk_irrelevance → Q23.Repair.dry_well_depth_bound → Q23.Repair.dry_well_generation_bound → Q23.Repair.dry_well_geometry_growth_inputs → Q23.Repair.dry_well_side_structure → Q23.Repair.dry_well_side_level_strict
```

### 6. `Q23.Repair.seven_layer_three_branches_of_rerouting`

- Lean 模块：`RepairDisk`
- 源码：`lean_new/src/RepairDisk.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_disk_irrelevance → Q23.Repair.dry_well_depth_bound → Q23.Repair.dry_well_generation_bound → Q23.Repair.dry_well_geometry_growth_inputs → Q23.Repair.seven_layer_three_branches → Q23.Repair.seven_layer_three_branches_of_rerouting
```

## 正规化（2）

### 1. `Q23.Repair.local_zero_cost_reduction`

- Lean 模块：`RepairUniquification`
- 源码：`lean_new/src/RepairUniquification.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_disk_irrelevance → Q23.Repair.local_uniquification → Q23.Repair.local_zero_cost_reduction
```

### 2. `Q23.Repair.normalization_same_class_parallel_eq`

- Lean 模块：`RepairUniquification`
- 源码：`lean_new/src/RepairUniquification.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.local_annulus_combing → Q23.Repair.local_disk_irrelevance → Q23.Repair.local_uniquification → Q23.Repair.normalization_simple → Q23.Repair.normalization_same_class_parallel_eq
```

## 局部供应 / 应用（3）

### 1. `Q23.Repair.combedDiskData_of_combing`

- Lean 模块：`RepairLocalStep`
- 源码：`lean_new/src/RepairLocalStep.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.singleEdge_of_threeBands → Q23.Repair.combedDiskData_of_threeBands → Q23.Repair.combedDiskData_of_combing
```

### 2. `Q23.Repair.local_failure_bounds_of_dual_decay`

- Lean 模块：`RepairLocalSupply`
- 源码：`lean_new/src/RepairLocalSupply.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.threeBands_supply_ae → Q23.Repair.uniformBandSupply_ae → Q23.Repair.commonLocalGood_ae → Q23.Repair.local_failure_bounds_of_dual_decay
```

### 3. `Q23.Repair.uniform_supply_of_commonLocalGood`

- Lean 模块：`RepairLocalSupply`
- 源码：`lean_new/src/RepairLocalSupply.lean`
- 当前状态：主定理依赖中直接含 `sorry`；待证明或进一步拆分。
- 一条已审计依赖路径：

```text
Q23.quenched_connective_constant → Q23.sparseRepair_ae → Q23.fineGeometricRepair_ae → Q23.Repair.common_singleEdge_inputs_ae → Q23.Repair.singleEdge_supply_ae → Q23.Repair.threeBands_supply_ae → Q23.Repair.uniformBandSupply_ae → Q23.Repair.uniform_supply_of_commonLocalGood
```

## 分派提醒

- 同一文件中的多个声明（例如 `RepairCombingSwitchFrame.lean`、`RepairDisk.lean`、`RepairUniquification.lean`）必须保持单文件单写者；若需并行，先把子引理放到独立新模块，并将父组合编译接通。
- `three_exterior_finite_surgery` 与 `trifurcation_count_boundary_bound` 可围绕 Harris 三叉结构协调，但必须分别完成各自的原声明。
- `annular_switch_frame`、`annular_switch_vertical_traces`、`annular_switch_exterior_trace` 和 `contract_frame` 是一组相关几何义务，不要把最终梳理结论偷放入输入证书。
- `dual_obstruction_of_finite_cover` 与 `finite_alternating_crossing` 依赖有限平面/对偶几何；不能只证明一个抽象的拓扑替代命题。
- 不得将这 21 条数量当作全文工作量的精确上界；继续拆分可能新增更多子定理。
