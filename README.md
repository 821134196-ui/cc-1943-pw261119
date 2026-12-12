# signature-layout — 印厂翻页次序与书帖版式的 Lean 4 验证器

对一摞双面纸**沿短边翻转、再中折**后的成书进行形式化建模，验证页码在读者
翻书次序下仍然连续，并提供成品页核验、断点续印与百万页工单的内存 / 吞吐保证。

仅依赖 Lean 核心库（**无 Mathlib**），全部定理零 `sorry` 通过机器检验。

## 需求与对应实现

| 需求 | 实现位置 |
| --- | --- |
| 纸张正反面建模 | `Geometry.lean`：`Side.front/back` |
| 中折后左 / 右半张 | `Geometry.lean`：`Half.left/right` |
| 正向 / 反向送纸 | `Geometry.lean`：`Feed.forward/reverse` → `feedRot` |
| 长边 / 短边翻转（两条相反命令） | `Geometry.lean`：`Flip` → `flipTransform` |
| 折叠后页面位置 | `Folding.lean`：`sheetSlotOfQ`、`slotAt` |
| 每个书帖翻阅页码连续 | `Signature.lean`：`pages_consecutive`、`placedAt_page_content` |
| 每个原页恰好出现一次 | `Signature.lean`：`content_surjective`、`content_unique`、`layout_nodup` |
| 末帖补白只在正文之后 | `Signature.lean`：`blanks_in_last_signature`、`blanks_after_content_in_sig`、`content_prefix` |
| 核验函数（纸面 / 方向 / 坐标） | `Press.lean`：`locate` → `Placement`（含 `Coord x y z`） |
| 紧凑内存表示（≤ 96 MiB） | `Packing.lean`：混合基数打包 + `encodePlaced_lt_radix`（< 2⁵⁴） |
| 高吞吐（≥ 150,000 版位/秒） | `Packing.lean`：`packedLayout`，基准见 `Bench.lean` |
| 暂停换纸后整纸恢复 | `Press.lean`：`confirmSheet`、`resumePosition`、`resume_skips_confirmed` |
| 已确认版式不随新设置改变 | `Press.lean`：`pressPlacedAt`、`confirmed_layout_immutable` |
| 四项验收场景 | `Tests.lean`（全部 `decide` 机器核验） |

## 模块地图

- **`Geometry.lean`** — 物理要素与几何变换。`Orientation` 四个朝向；
  长边翻转为竖直镜像 `mirrorV`、短边翻转为水平镜像 `mirrorH`，两轴互相垂直，
  故 `flipTransform_commands_differ` 证明两条翻转命令在任何朝向上都不相同；
  反向送纸等价于整纸旋转 180°（`feedRot`）。
- **`Folding.lean`** — 一个书帖内 4N 个版位的固定次序 `q = 0..3`
  （正面右 → 反面左 → 反面右 → 正面左）。`slotAt` 把阅读位置映射到
  「第几张纸 × 哪个半区」，并证明其单射、满射、`foldedSlots` 无重复。
- **`Signature.lean`** — 页码分配、补白与三大正确性性质。
  `pageAt` 让位置 `p < M` 为正文页、其余为补白；`padLen` 把总版位凑成帖长整数倍。
- **`Packing.lean`** — 把每条落版记录（不含可由下标恢复的书帖号）按混合基数
  打进一个 `Nat`，并证明打包 / 解码往返恒等（`encode_decode_roundtrip`）与
  编码上界（`encodePlaced_lt_radix`）。
- **`Press.lean`** — 机器状态 `PressState`（只记录已确认整纸数 + 冻结配置）、
  整纸确认、断点续印、换设置不可变性，以及成品核验 `locate`。
- **`Tests.lean`** — 四项验收场景（见下）。
- **`Bench.lean`** — 可执行基准（`signature-bench`）。

## 四项验收场景（`Tests.lean`）

1. **一页短帖**：`M=1`、帖长 4，总版位补到 4；位置 0 是正文页 0，
   位置 1–3 全为补白且都在唯一的第 0 帖、排在正文之后。
2. **刚好填满**：`M=8` 被帖长 4 整除，`padLen = 0`，无任何补白版位，恰好两帖。
3. **长短边翻转相反**：四个基础朝向上两条命令结果都不同；同一版位在两种
   翻转配置下加工朝向不同。
4. **最后一次送纸确认丢失**：确认计数回退一张整纸，恢复点恰好回退 4 个版位，
   即只重做丢失的那一张；已确认版位由冻结配置决定，新设置无法触及。

## 内存与吞吐

编码自低位起的基数序列为 `q(4) · sheet(2²¹) · blank(2) · page(2²⁸) · orient(4)`，
总基数 `R = 2⁵⁴ < 2⁶³`。任何合法编码都被 `encodePlaced_lt_radix` 证明小于 `R`，
在 Lean 运行时是单字长立即数（small `Nat`），`Array Nat` 每元素有效载荷 8 字节：
百万版位 ≈ 8 MiB，实测约 7 MiB，远低于 96 MiB 预算。

运行基准（默认百万页，可传参）：

```bash
lake build signature-bench
./.lake/build/bin/signature-bench            # m = 1,000,000
./.lake/build/bin/signature-bench 1000003    # 触发末帖补白
```

参考实测（本环境）：吞吐约 **1,000–1,150 万版位/秒**（要求 ≥ 15 万），
有效载荷约 **7 MiB**（上限 96 MiB），所有编码均 < 2⁵⁴。

## 构建

```bash
lake build      # 构建库与全部证明（零 sorry）
```

工具链固定在 `lean-toolchain`（Lean v4.36.0），仅用核心库，无外部依赖。
