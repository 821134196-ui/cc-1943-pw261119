/-
# 百万页工单的吞吐与内存基准

测量两件事，对应需求中的两条非功能指标：

1. **吞吐**：生成 1,000,000 个正文页对应的全部打包版位
   （`packedLayout`，每个版位一个混合基数小 `Nat`），要求至少
   150,000 版位 / 秒。
2. **内存**：每个编码恒小于 `2^54`（见 `encodePlaced_lt_radix`），在 Lean
   运行时是单字长立即数（small `Nat`），`Array Nat` 的有效载荷为每元素
   8 字节。百万版位有效载荷 ≈ 8 MiB，连同数组簿记与机器状态远低于 96 MiB。

用法：`lake run signature-bench`，可选命令行参数指定正文页数。
-/

import SignatureLayout.Packing
import SignatureLayout.Press

open SignatureLayout

/-- 基准配置：每帖 4 张纸（帖长 16），短边翻转，正向送纸 -/
def benchCfg : Config := ⟨4, by decide, .shortEdge, .forward⟩

/-- 机器支持范围内的打包前提（页码 < 2^28，每帖张数 < 2^21） -/
theorem bench_page_bound : (1000000 : Nat) ≤ pageBound := by decide
theorem bench_sheet_bound : benchCfg.sheetsPerSig < radixSheet := by decide

/-- 计时运行：返回（总版位数，耗时毫秒，最大编码，编码是否全部 < 2^54） -/
def runBench (m : Nat) : IO (Nat × Nat × Nat × Bool) := do
  let cfg := benchCfg
  let t0 ← IO.monoMsNow
  -- 生成紧凑铺版数组（核心被测对象）
  let arr := packedLayout cfg m
  let t1 ← IO.monoMsNow
  let n := arr.size
  -- 扫描一遍，统计最大编码并核验上界 2^54
  let cap := 2 ^ 54
  let mut maxCode := 0
  let mut allSmall := true
  for code in arr do
    if code > maxCode then maxCode := code
    if code ≥ cap then allSmall := false
  let t2 ← IO.monoMsNow
  pure (n, t2 - t0, maxCode, allSmall)

/-- 8 字节有效载荷的内存估算（不含数组簿记开销，单位 MiB） -/
def payloadMiB (n : Nat) : Nat := n * 8 / (1024 * 1024)

def main (args : List String) : IO UInt32 := do
  let m : Nat :=
    match args with
    | s :: _ => s.toNat?.getD 1000000
    | _ => 1000000
  IO.println s!"正文页数 m = {m}"
  IO.println s!"帖长 S = {benchCfg.sigSize}（每帖 {benchCfg.sheetsPerSig} 张双面纸）"
  let (n, ms, maxCode, allSmall) ← runBench m
  let totalMs := if ms = 0 then 1 else ms
  let perSec : Nat := n * 1000 / totalMs
  IO.println "------------------------------------------------------------"
  IO.println s!"总版位数（含末帖补白） = {n}"
  IO.println s!"生成 + 扫描耗时        = {ms} ms"
  IO.println s!"吞吐                   = {perSec} 版位/秒"
  IO.println s!"最大编码               = {maxCode}（2^54 = {2 ^ 54}）"
  let smallLabel := if allSmall then "是" else "否"
  IO.println s!"全部编码 < 2^54（小 Nat） = {smallLabel}"
  IO.println s!"有效载荷估算           ≈ {payloadMiB n} MiB（每元素 8 字节）"
  IO.println "------------------------------------------------------------"
  -- 指标判定
  let throughputOK := perSec ≥ 150000
  let memoryOK := payloadMiB n ≤ 96
  let boundOK := allSmall
  let tLabel := if throughputOK then "达标" else "未达标"
  let mLabel := if memoryOK then "达标" else "未达标"
  let bLabel := if boundOK then "达标" else "未达标"
  IO.println s!"吞吐 ≥ 150,000 版位/秒 : {tLabel}"
  IO.println s!"有效载荷 ≤ 96 MiB      : {mLabel}"
  IO.println s!"编码上界 2^54          : {bLabel}"
  if throughputOK ∧ memoryOK ∧ boundOK then
    IO.println "结论：全部非功能指标达标。"
    pure 0
  else
    IO.println "结论：存在未达标指标。"
    pure 1
