/-
# 中折书帖的版位与页码生成

一张双面纸沿短边翻转、再中折之后，按读者翻书次序，一个书帖内
第 `p` 个版位（`p = 0 .. 4N-1`）的纸张与半区由 `slotAt` 给出。
页码采用标准套帖规律：最外张先出 `4N-1` / `0`，向内依次 `4N-3` / `2`，
反面再出 `1` / `4N-2` …… 整帖读完页码连续。
-/

import SignatureLayout.Geometry

namespace SignatureLayout

open Orientation

/-- 四个半区编码到物理纸面 / 半张的固定次序（阅读次序 0..3） -/
def sheetSlotOfQ : Fin 4 → SheetSlot
  | 0 => ⟨.front, .right⟩
  | 1 => ⟨.back, .left⟩
  | 2 => ⟨.back, .right⟩
  | 3 => ⟨.front, .left⟩

/-- 书帖内第 `i` 张纸（`i < N`）在中折后的四个半区顺序 -/
def sheetSlotAt (n i : Nat) (_hi : i < n) (q : Fin 4) : SheetSlot :=
  sheetSlotOfQ q

/-- 编码 / 解码：`SheetSlot` 与 `0..3` 一一对应 -/
def SheetSlot.encode : SheetSlot → Fin 4
  | ⟨.front, .right⟩ => 0
  | ⟨.back, .left⟩   => 1
  | ⟨.back, .right⟩  => 2
  | ⟨.front, .left⟩  => 3

theorem SheetSlot.encode_decode : ∀ (s : SheetSlot), sheetSlotOfQ s.encode = s
  | ⟨.front, .right⟩ => rfl
  | ⟨.back, .left⟩   => rfl
  | ⟨.back, .right⟩  => rfl
  | ⟨.front, .left⟩  => rfl

theorem SheetSlot.decode_encode : ∀ (q : Fin 4), (sheetSlotOfQ q).encode = q
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

/-- `SheetSlot.encode` 单射 -/
theorem SheetSlot.encode_injective {a b : SheetSlot} (h : a.encode = b.encode) :
    a = b := by
  have key : sheetSlotOfQ a.encode = sheetSlotOfQ b.encode := by rw [h]
  rwa [SheetSlot.encode_decode, SheetSlot.encode_decode] at key

/-- 阅读位置 `p < 4N` 对应的书帖版位（纸张 + 纸面 + 半区） -/
def slotAt (n p : Nat) (_hp : p < 4 * n) : Slot :=
  let i := p / 4
  let q : Fin 4 := ⟨p % 4, Nat.mod_lt p (by decide : 0 < 4)⟩
  ⟨i, sheetSlotOfQ q⟩

theorem slotAt_sheet (n p : Nat) (_hp : p < 4 * n) :
    (slotAt n p _hp).sheet = p / 4 := rfl

/-- 版位编码，用于证明版位两两不同且恰好覆盖全部 4N 个版位 -/
def Slot.encode (s : Slot) : Nat := 4 * s.sheet + s.pos.encode

theorem slotAt_encode (n p : Nat) (hp : p < 4 * n) :
    (slotAt n p hp).encode = p := by
  simp [slotAt, Slot.encode, SheetSlot.decode_encode]
  omega

/-- `Slot.encode` 单射：同一编码必为同一版位 -/
theorem Slot.encode_injective {s t : Slot} (h : s.encode = t.encode) : s = t := by
  have hq1 : (s.pos.encode : Nat) < 4 := Fin.is_lt _
  have hq2 : (t.pos.encode : Nat) < 4 := Fin.is_lt _
  have hs : s.sheet = t.sheet := by
    simp only [Slot.encode] at h
    omega
  have hq : (s.pos.encode : Nat) = t.pos.encode := by
    simp only [Slot.encode] at h
    omega
  have hq' : s.pos.encode = t.pos.encode := Fin.eq_of_val_eq hq
  have hp : s.pos = t.pos := SheetSlot.encode_injective hq'
  exact Slot.ext hs hp

/-- `slotAt` 单射：不同阅读位置必落在不同版位上 -/
theorem slotAt_injective (n : Nat) :
    ∀ (p1 p2 : Nat) (h1 : p1 < 4 * n) (h2 : p2 < 4 * n),
      slotAt n p1 h1 = slotAt n p2 h2 → p1 = p2 := by
  intro p1 p2 h1 h2 h
  have := congrArg Slot.encode h
  rwa [slotAt_encode, slotAt_encode] at this

/-- `slotAt` 满射：书帖的每个版位都会被某个阅读位置覆盖 -/
theorem slotAt_surjective (n : Nat) (_hn : 0 < n) (s : Slot) (hs : s.sheet < n) :
    ∃ (p : Nat) (hp : p < 4 * n), slotAt n p hp = s := by
  let p : Nat := 4 * s.sheet + s.pos.encode
  have hq : (s.pos.encode : Nat) < 4 := Fin.is_lt _
  have hp : p < 4 * n := by dsimp only [p]; omega
  have hdiv : p / 4 = s.sheet := by dsimp only [p]; omega
  have hmod : p % 4 = s.pos.encode := by dsimp only [p]; omega
  have henc : (slotAt n p hp).encode = s.encode := by
    simp [Slot.encode, slotAt, hdiv, hmod, SheetSlot.decode_encode]
  exact ⟨p, hp, Slot.encode_injective henc⟩

/-- 一个书帖按翻书次序排列的全部版位 -/
def foldedSlots (n : Nat) : List Slot :=
  List.ofFn fun p : Fin (4 * n) => slotAt n p (Fin.is_lt p)

theorem length_foldedSlots (n : Nat) : (foldedSlots n).length = 4 * n := by
  simp [foldedSlots]

theorem getElem?_foldedSlots (n : Nat) (p : Nat) (hp : p < 4 * n) :
    (foldedSlots n)[p]? = some (slotAt n p hp) := by
  rw [foldedSlots, List.getElem?_ofFn, dite_eq_left hp]

/-- 折叠版位两两不同 -/
theorem foldedSlots_nodup (n : Nat) : (foldedSlots n).Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj heq
  have hi' : i < 4 * n := by rwa [length_foldedSlots] at hi
  have hj' : j < 4 * n := by rwa [length_foldedSlots] at hj
  have heq' : slotAt n i hi' = slotAt n j hj' := by
    simpa [foldedSlots, List.getElem_ofFn] using heq
  exact slotAt_injective n i j hi' hj' heq'

/-- 折叠版位恰好覆盖书帖内的全部纸张 × 半区 -/
theorem foldedSlots_mem_iff (n : Nat) (hn : 0 < n) (s : Slot) :
    s ∈ foldedSlots n ↔ s.sheet < n := by
  rw [foldedSlots, List.mem_ofFn]
  constructor
  · rintro ⟨p, rfl⟩
    rw [slotAt_sheet]
    exact Nat.div_lt_of_lt_mul (Fin.is_lt p)
  · intro hs
    obtain ⟨p, hp, rfl⟩ := slotAt_surjective n hn s hs
    exact ⟨⟨p, hp⟩, rfl⟩

end SignatureLayout
