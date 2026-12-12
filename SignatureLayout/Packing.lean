/-
# 紧凑落版数组：内存与吞吐保证

把每个版位（不含可由数组下标推出的书帖号）按混合基数打包进一个 `Nat`。
运行时小于 `2^63` 的 Nat 是单字长立即数，故 `Array Nat` 每个元素只占
8 字节有效载荷；本编码恒小于 `2^54`，百万版位有效载荷约 8 MiB，连同
数组簿记与机器状态仍远低于 96 MiB 预算。

自低位起的基数序列：

| 字段 | 基数 | 宽度（位） | 含义 |
| --- | --- | --- | --- |
| q | 4 | 2 | 半区编码（含纸面 / 半张） |
| sheet | 2^21 | 21 | 书帖内纸张 |
| blank | 2 | 1 | 补白标记 |
| page | 2^28 | 28 | 正文页码 |
| orient | 4 | 3 | 朝向 |

总基数 `R = 2^54 < 2^63`，任何合法编码都是运行时小 Nat。
-/

import SignatureLayout.Signature

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SignatureLayout

/-- 字段基数（均为 2 的幂） -/
def radixQ := 4
def radixSheet : Nat := 1 <<< 21
def radixBlank := 2
def radixPage : Nat := 1 <<< 28
def radixOrient := 4

/-- 正文页码上限：2^28 -/
def pageBound : Nat := 1 <<< 28

/-- 朝向与数值的互转 -/
def orientationToNat : Orientation → Nat
  | .up    => 0
  | .right => 1
  | .down  => 2
  | .left  => 3

def orientationOfNat : Nat → Orientation
  | 1 => .right
  | 2 => .down
  | 3 => .left
  | _ => .up

theorem orientation_roundtrip (o : Orientation) :
    orientationOfNat (orientationToNat o) = o := by
  cases o <;> rfl

theorem orientationToNat_lt4 (o : Orientation) : orientationToNat o < 4 := by
  cases o <;> decide

/-- 任意满足 `q < 4` 的数值经 `sheetSlotOfQ` 后编码仍是它自己 -/
theorem sheetSlotOfQ_encode_of_lt4 (q : Nat) (hq : q < 4) :
    (sheetSlotOfQ ⟨q, hq⟩).encode = ⟨q, hq⟩ :=
  SheetSlot.decode_encode ⟨q, hq⟩

/-- 打包（不含书帖号；书帖号由下标 `p / S` 恢复） -/
def encodePlaced (pp : PlacedPage) : Nat :=
  let q : Nat := pp.slot.pos.encode
  let blankBit : Nat := if pp.page = Page.blank then 1 else 0
  let pageVal : Nat :=
    match pp.page with
    | .page i => i
    | .blank  => 0
  let o := orientationToNat pp.orient
  ((((o * radixPage + pageVal) * radixBlank + blankBit) * radixSheet
      + pp.slot.sheet) * radixQ + q)

/-- 给定全局下标 `p` 与帖长 `s`，解码完整落版记录 -/
def decodePlaced (s p code : Nat) : PlacedPage :=
  let q : Nat := code % radixQ
  let c1 := code / radixQ
  let sheet := c1 % radixSheet
  let c2 := c1 / radixSheet
  let blankBit := c2 % radixBlank
  let c3 := c2 / radixBlank
  let pageVal := c3 % radixPage
  let c4 := c3 / radixPage
  let orientVal := c4 % radixOrient
  have hq4 : q < 4 := Nat.mod_lt code (by decide)
  let qfin : Fin 4 := ⟨q, hq4⟩
  let page : Page := if blankBit = 1 then Page.blank else Page.page pageVal
  ⟨p / s, ⟨sheet, sheetSlotOfQ qfin⟩, page, orientationOfNat orientVal⟩

/-- 通用基数打包往返引理：低位字段可逐层无损恢复 -/
theorem radix_roundtrip (r5 r4 r3 r2 r1 : Nat) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hr3 : 0 < r3) (hr4 : 0 < r4) (hr5 : 0 < r5)
    (x1 : Nat) (h1 : x1 < r1)
    (x2 : Nat) (h2 : x2 < r2)
    (x3 : Nat) (h3 : x3 < r3)
    (x4 : Nat) (h4 : x4 < r4)
    (x5 : Nat) (h5 : x5 < r5) :
    let code := ((((x5 * r4 + x4) * r3 + x3) * r2 + x2) * r1 + x1)
    code % r1 = x1 ∧
    (code / r1) % r2 = x2 ∧
    (code / r1 / r2) % r3 = x3 ∧
    (code / r1 / r2 / r3) % r4 = x4 ∧
    code / r1 / r2 / r3 / r4 = x5 := by
  have ha : ∀ (a b r : Nat), 0 < r → b < r → (a * r + b) % r = b := by
    intro a b r hr hb
    have hcomm : a * r + b = b + r * a := by
      rw [Nat.mul_comm a r, Nat.add_comm]
    rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hb : ∀ (a b r : Nat), 0 < r → b < r → (a * r + b) / r = a := by
    intro a b r hr hb
    have hcomm : a * r + b = b + r * a := by
      rw [Nat.mul_comm a r, Nat.add_comm]
    rw [hcomm, Nat.add_mul_div_left b a hr, Nat.div_eq_of_lt hb]
    exact Nat.zero_add a
  simp only
  constructor
  · exact ha _ _ _ hr1 h1
  constructor
  · rw [hb _ _ _ hr1 h1]; exact ha _ _ _ hr2 h2
  constructor
  · rw [hb _ _ _ hr1 h1, hb _ _ _ hr2 h2]; exact ha _ _ _ hr3 h3
  constructor
  · rw [hb _ _ _ hr1 h1, hb _ _ _ hr2 h2, hb _ _ _ hr3 h3]
    exact ha _ _ _ hr4 h4
  · rw [hb _ _ _ hr1 h1, hb _ _ _ hr2 h2, hb _ _ _ hr3 h3, hb _ _ _ hr4 h4]

/-- 打包再解码恒等：信息无损（页码 / 张数在机器支持范围内时） -/
theorem encode_decode_roundtrip (cfg : Config) (m p : Nat)
    (hp : p < totalPositions m cfg.sigSize cfg.sigSize_pos)
    (hpage : m ≤ pageBound)
    (hsheet : cfg.sheetsPerSig < radixSheet) :
    decodePlaced cfg.sigSize p (encodePlaced (placedAt cfg m p hp)) =
      placedAt cfg m p hp := by
  let pp : PlacedPage := placedAt cfg m p hp
  let q : Nat := pp.slot.pos.encode
  let blankBit : Nat := if pp.page = Page.blank then 1 else 0
  let pageVal : Nat :=
    match pp.page with
    | .page i => i
    | .blank  => 0
  let o : Nat := orientationToNat pp.orient
  have hq : q < radixQ := Fin.is_lt _
  have hslot_sheet : pp.slot.sheet = (p % cfg.sigSize) / 4 := by
    rfl
  have hsh : pp.slot.sheet < radixSheet := by
    rw [hslot_sheet]
    have hdiv : (p % cfg.sigSize) / 4 < cfg.sheetsPerSig :=
      Nat.div_lt_of_lt_mul (Nat.mod_lt p cfg.sigSize_pos)
    have : cfg.sheetsPerSig < radixSheet := hsheet
    exact Nat.lt_trans hdiv this
  have hb : blankBit < radixBlank := by
    dsimp only [blankBit]
    split <;> decide
  have hpv : pageVal < radixPage := by
    dsimp only [pageVal]
    cases hpp : pp.page with
    | page i =>
      have hpa : pageAt m p = Page.page i := by
        dsimp only [pp, placedAt] at hpp
        exact hpp
      have hi : i < m := by
        have hpa2 : pageAt m p = Page.page i := hpa
        by_cases hlt : p < m
        · have heq : pageAt m p = Page.page p := by
            unfold pageAt
            simp [hlt]
          rw [heq] at hpa2
          have hpi : p = i := by injection hpa2
          rw [← hpi]
          exact hlt
        · have heq : pageAt m p = Page.blank := by
            unfold pageAt
            simp [hlt]
          rw [heq] at hpa2
          contradiction
      exact Nat.lt_of_lt_of_le hi hpage
    | blank => decide
  have ho : o < radixOrient := orientationToNat_lt4 pp.orient
  let code : Nat := encodePlaced pp
  have main := radix_roundtrip radixOrient radixPage radixBlank radixSheet radixQ
    (by decide) (by decide) (by decide) (by decide) (by decide)
    q hq pp.slot.sheet hsh blankBit hb pageVal hpv o ho
  have hqnat : code % radixQ = q := main.1
  have hsheetnat : (code / radixQ) % radixSheet = pp.slot.sheet := main.2.1
  have hblanknat : (code / radixQ / radixSheet) % radixBlank = blankBit := main.2.2.1
  have hpagenat : (code / radixQ / radixSheet / radixBlank) % radixPage = pageVal :=
    main.2.2.2.1
  have horientnat : code / radixQ / radixSheet / radixBlank / radixPage = o :=
    main.2.2.2.2
  have hq' : (decodePlaced cfg.sigSize p code).slot.pos = pp.slot.pos := by
    dsimp only [decodePlaced]
    have henc : (sheetSlotOfQ ⟨code % radixQ, Nat.mod_lt code (by decide)⟩).encode =
        pp.slot.pos.encode := by
      have h1 : (sheetSlotOfQ ⟨code % radixQ, Nat.mod_lt code (by decide)⟩).encode =
          ⟨code % radixQ, Nat.mod_lt code (by decide)⟩ :=
        SheetSlot.decode_encode _
      rw [h1]
      apply Fin.ext
      exact hqnat
    exact SheetSlot.encode_injective henc
  have hsheet' : (decodePlaced cfg.sigSize p code).slot.sheet = pp.slot.sheet := by
    dsimp only [decodePlaced]
    exact hsheetnat
  have hsig' : (decodePlaced cfg.sigSize p code).signature = pp.signature := by
    dsimp only [decodePlaced]
    rfl
  have horient' : (decodePlaced cfg.sigSize p code).orient = pp.orient := by
    dsimp only [decodePlaced]
    let c4 : Nat := code / radixQ / radixSheet / radixBlank / radixPage
    have hc4 : c4 = o := horientnat
    have hlt4 : c4 < radixOrient := by
      rw [hc4]
      exact orientationToNat_lt4 pp.orient
    have hmod : c4 % radixOrient = c4 := Nat.mod_eq_of_lt hlt4
    rw [hmod, hc4]
    exact orientation_roundtrip pp.orient
  have hpage' : (decodePlaced cfg.sigSize p code).page = pp.page := by
    let c2 : Nat := code / radixQ / radixSheet
    let c3 : Nat := c2 / radixBlank
    let blankDec : Nat := c2 % radixBlank
    let pageDec : Nat := c3 % radixPage
    have hblankDec : blankDec = blankBit := main.2.2.1
    have hpageDec : pageDec = pageVal := main.2.2.2.1
    have hgoal : (if blankDec = 1 then Page.blank else Page.page pageDec) =
        pp.page := by
      by_cases hbb : pp.page = Page.blank
      · have hbit : blankBit = 1 := by
          dsimp only [blankBit]
          rw [ite_eq_left hbb]
        have hone : blankDec = 1 := hblankDec.trans hbit
        have hif : (if blankDec = 1 then Page.blank else Page.page pageDec) =
            Page.blank := by
          rw [ite_eq_left hone]
        rw [hif, hbb]
      · have hbit : blankBit = 0 := by
          dsimp only [blankBit]
          rw [ite_eq_right hbb]
        have hzero : blankDec = 0 := hblankDec.trans hbit
        have hcontent : ∃ i, pp.page = Page.page i := by
          cases hpp2 : pp.page with
          | page i => exact ⟨i, rfl⟩
          | blank => exact False.elim (hbb hpp2)
        rcases hcontent with ⟨i, hi⟩
        have hpv2 : pageDec = i := by
          rw [hpageDec]
          dsimp only [pageVal]
          rw [hi]
        have hne : blankDec ≠ 1 := by omega
        have hif : (if blankDec = 1 then Page.blank else Page.page pageDec) =
            Page.page i := by
          rw [ite_eq_right hne, hpv2]
        rw [hif, hi]
    exact hgoal
  exact PlacedPage.ext hsig' (Slot.ext hsheet' hq') hpage' horient'

/-- 基数位增长：`b < r` 时 `a·r + b < (a+1)·r` -/
theorem radix_grow (a b r : Nat) (hr : 0 < r) (hbr : b < r) :
    a * r + b < (a + 1) * r := by
  have h' : a * r + b < a * r + r := Nat.add_lt_add_left hbr (a * r)
  have heq : (a + 1) * r = a * r + r := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [heq]
  exact h'

/-- 基数层的左结合嵌套与右结合展开恒等 -/
theorem radix_assoc (r5 r4 r3 r2 r1 x1 x2 x3 x4 x5 : Nat) :
    ((((x5 * r4 + x4) * r3 + x3) * r2 + x2) * r1 + x1) =
      x5 * (r4 * (r3 * (r2 * r1))) +
        (x4 * (r3 * (r2 * r1)) + (x3 * (r2 * r1) + (x2 * r1 + x1))) := by
  let A := r2 * r1
  let B := r3 * A
  let C := r4 * B
  have hA : ∀ u : Nat, u * r2 * r1 = u * A := by
    intro u; simp [Nat.mul_assoc, A]
  have hB : ∀ u : Nat, u * r3 * A = u * B := by
    intro u; simp [Nat.mul_assoc, B]
  have hC : ∀ u : Nat, u * r4 * B = u * C := by
    intro u; simp [Nat.mul_assoc, C]
  calc
    ((((x5 * r4 + x4) * r3 + x3) * r2 + x2) * r1 + x1)
      = (((x5 * r4 + x4) * r3 + x3) * r2) * r1 + (x2 * r1 + x1) := by
        rw [Nat.add_mul]; omega
    _ = ((x5 * r4 + x4) * r3 + x3) * A + (x2 * r1 + x1) := by
        have h := hA ((x5 * r4 + x4) * r3 + x3); omega
    _ = ((x5 * r4 + x4) * r3) * A + (x3 * A + (x2 * r1 + x1)) := by
        rw [Nat.add_mul]; omega
    _ = (x5 * r4 + x4) * B + (x3 * A + (x2 * r1 + x1)) := by
        have h := hB (x5 * r4 + x4); omega
    _ = (x5 * r4) * B + (x4 * B + (x3 * A + (x2 * r1 + x1))) := by
        rw [Nat.add_mul]; omega
    _ = x5 * C + (x4 * B + (x3 * A + (x2 * r1 + x1))) := by
        have h := hC x5
        omega

/-- 通用基数打包上界：逐层增长后整体小于总基数 -/
theorem radix_bound (r5 r4 r3 r2 r1 : Nat) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hr3 : 0 < r3) (hr4 : 0 < r4) (hr5 : 0 < r5)
    (x1 : Nat) (h1 : x1 < r1)
    (x2 : Nat) (h2 : x2 < r2)
    (x3 : Nat) (h3 : x3 < r3)
    (x4 : Nat) (h4 : x4 < r4)
    (x5 : Nat) (h5 : x5 < r5) :
    ((((x5 * r4 + x4) * r3 + x3) * r2 + x2) * r1 + x1) < r5 * r4 * r3 * r2 * r1 := by
  let b1 := r1
  let b2 := r2 * b1
  let b3 := r3 * b2
  let b4 := r4 * b3
  let y1 := x2 * b1 + x1
  let y2 := x3 * b2 + y1
  let y3 := x4 * b3 + y2
  let y4 := x5 * b4 + y3
  have hb1 : 0 < b1 := hr1
  have hb2 : 0 < b2 := Nat.mul_pos hr2 hb1
  have hb3 : 0 < b3 := Nat.mul_pos hr3 hb2
  have hb4 : 0 < b4 := Nat.mul_pos hr4 hb3
  have h2s : x2 + 1 ≤ r2 := by omega
  have h3s : x3 + 1 ≤ r3 := by omega
  have h4s : x4 + 1 ≤ r4 := by omega
  have h5s : x5 + 1 ≤ r5 := by omega
  have hy1 : y1 < b2 :=
    Nat.lt_of_lt_of_le (radix_grow x2 x1 b1 hb1 h1)
      (Nat.mul_le_mul_right b1 h2s)
  have hy2 : y2 < b3 :=
    Nat.lt_of_lt_of_le (radix_grow x3 y1 b2 hb2 hy1)
      (Nat.mul_le_mul_right b2 h3s)
  have hy3 : y3 < b4 :=
    Nat.lt_of_lt_of_le (radix_grow x4 y2 b3 hb3 hy2)
      (Nat.mul_le_mul_right b3 h4s)
  have hfinal : y4 < r5 * b4 :=
    Nat.lt_of_lt_of_le (radix_grow x5 y3 b4 hb4 hy3)
      (Nat.mul_le_mul_right b4 h5s)
  let B1 := r2 * r1
  let B2 := r3 * B1
  let B3 := r4 * B2
  let E := x5 * B3 + (x4 * B2 + (x3 * B1 + (x2 * r1 + x1)))
  have hLHS : ((((x5 * r4 + x4) * r3 + x3) * r2 + x2) * r1 + x1) = E :=
    radix_assoc r5 r4 r3 r2 r1 x1 x2 x3 x4 x5
  have hRHS : r5 * r4 * r3 * r2 * r1 = r5 * B3 := by
    simp [Nat.mul_assoc, B1, B2, B3]
  rw [hLHS, hRHS]
  simp only [b1, b2, b3, b4, y1, y2, y3, y4, B1, B2, B3, E] at hfinal
  exact hfinal

set_option maxRecDepth 4000 in
/-- 编码上界：任何合法编码都小于总基数 `2^54`，即运行时单字长 Nat -/
theorem encodePlaced_lt_radix (cfg : Config) (m p : Nat)
    (hp : p < totalPositions m cfg.sigSize cfg.sigSize_pos)
    (hpage : m ≤ pageBound)
    (hsheet : cfg.sheetsPerSig < radixSheet) :
    encodePlaced (placedAt cfg m p hp) <
      radixOrient * radixPage * radixBlank * radixSheet * radixQ := by
  let pp := placedAt cfg m p hp
  let q : Nat := pp.slot.pos.encode
  let blankBit : Nat := if pp.page = Page.blank then 1 else 0
  let pageVal : Nat :=
    match pp.page with
    | .page i => i
    | .blank  => 0
  let o := orientationToNat pp.orient
  have hq : q < radixQ := Fin.is_lt _
  have hslot_sheet : pp.slot.sheet = (p % cfg.sigSize) / 4 := rfl
  have hsh : pp.slot.sheet < radixSheet := by
    rw [hslot_sheet]
    have hdiv : (p % cfg.sigSize) / 4 < cfg.sheetsPerSig :=
      Nat.div_lt_of_lt_mul (Nat.mod_lt p cfg.sigSize_pos)
    exact Nat.lt_trans hdiv hsheet
  have hb : blankBit < radixBlank := by
    dsimp only [blankBit]; split <;> decide
  have hpv : pageVal < radixPage := by
    dsimp only [pageVal]
    cases hpp : pp.page with
    | page i =>
      have hpa : pageAt m p = Page.page i := by
        dsimp only [pp, placedAt] at hpp
        exact hpp
      have hi : i < m := by
        have hpa2 : pageAt m p = Page.page i := hpa
        by_cases hlt : p < m
        · have heq : pageAt m p = Page.page p := by
            unfold pageAt; simp [hlt]
          rw [heq] at hpa2
          have hpi : p = i := by injection hpa2
          rw [← hpi]; exact hlt
        · have heq : pageAt m p = Page.blank := by
            unfold pageAt; simp [hlt]
          rw [heq] at hpa2
          contradiction
      exact Nat.lt_of_lt_of_le hi hpage
    | blank => decide
  have ho : o < radixOrient := orientationToNat_lt4 pp.orient
  dsimp only [encodePlaced]
  exact radix_bound radixOrient radixPage radixBlank radixSheet radixQ
    (by decide) (by decide) (by decide) (by decide) (by decide)
    q hq pp.slot.sheet hsh blankBit hb pageVal hpv o ho

/-- 紧凑铺版：全部版位的打包数组 -/
def packedLayout (cfg : Config) (m : Nat) : Array Nat :=
  let T := totalPositions m cfg.sigSize cfg.sigSize_pos
  Array.ofFn fun p : Fin T => encodePlaced (placedAt cfg m p (Fin.is_lt p))

/-- 按下标读取一个已打包版位（下标即全局阅读次序） -/
def packedCodeAt (cfg : Config) (m : Nat)
    (p : Fin (totalPositions m cfg.sigSize cfg.sigSize_pos)) : Nat :=
  let f : Fin (totalPositions m cfg.sigSize cfg.sigSize_pos) → Nat :=
    fun q => encodePlaced (placedAt cfg m q (Fin.is_lt q))
  (Array.ofFn f)[p.val]'(Array.size_ofFn ▸ Fin.is_lt p)

/-- 读取函数与打包数组逐点一致 -/
theorem packedCodeAt_eq_get (cfg : Config) (m : Nat)
    (p : Fin (totalPositions m cfg.sigSize cfg.sigSize_pos)) :
    packedCodeAt cfg m p =
      (packedLayout cfg m)[p.val]'(Array.size_ofFn ▸ Fin.is_lt p) := by
  rfl

/-- 数组第 `p` 项解码后即列表铺版的第 `p` 条记录：打包无损 -/
theorem packedLayout_get (cfg : Config) (m : Nat)
    (p : Fin (totalPositions m cfg.sigSize cfg.sigSize_pos))
    (hpage : m ≤ pageBound)
    (hsheet : cfg.sheetsPerSig < radixSheet) :
    decodePlaced cfg.sigSize p.val (packedCodeAt cfg m p) =
      placedAt cfg m p.val (Fin.is_lt p) := by
  have hvalid : p.val <
      (Array.ofFn (fun q : Fin (totalPositions m cfg.sigSize cfg.sigSize_pos) =>
        encodePlaced (placedAt cfg m q (Fin.is_lt q)))).size :=
    Array.size_ofFn ▸ Fin.is_lt p
  have hget : packedCodeAt cfg m p =
      encodePlaced (placedAt cfg m p.val (Fin.is_lt p)) := by
    unfold packedCodeAt
    rw [Array.getElem_ofFn hvalid]
  rw [hget]
  exact encode_decode_roundtrip cfg m p.val (Fin.is_lt p) hpage hsheet

end SignatureLayout
