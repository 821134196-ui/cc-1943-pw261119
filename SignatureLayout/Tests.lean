/-
# 四项验收场景

1. **一页短帖**：`M = 1`、每帖一张（`N = 1`，帖长 4）。总版位补齐到 4，
   位置 0 是正文页 0，位置 1–3 全部是补白，且都落在第 0 帖（唯一一帖）的
   正文之后。
2. **刚好填满**：正文页数被帖长整除时补白数为 0，没有任何补白版位。
3. **长短边翻转命令相反**：同一基础朝向下，长边与短边翻转结果必然不同。
4. **最后一次送纸确认丢失**：确认计数回退一张整纸，恢复点恰好回退 4 个
   版位，即只重做丢失的那一张，已确认整纸的版式不变。

所有断言用 `decide` / `#eval` 执行，核心性质再附机器核验的 `theorem`。
-/

import SignatureLayout.Press

namespace SignatureLayout.Tests

open Orientation

/-- 标准小配置：每帖一张纸，短边翻转，正向送纸 -/
def cfgShort : Config := ⟨1, by decide, .shortEdge, .forward⟩

/-- 长边翻转的对照配置（张数 / 送纸相同，仅翻转轴相反） -/
def cfgLong : Config := ⟨1, by decide, .longEdge, .forward⟩

/- ===== 场景一：一页短帖 ===== -/

/-- 一页工单的总版位数：补到 4 -/
theorem short_one_page_total :
    totalPositions 1 cfgShort.sigSize cfgShort.sigSize_pos = 4 := by decide

/-- 位置 0 是正文页 0 -/
theorem short_first_page_is_content :
    (placedAt cfgShort 1 0 (by decide)).page = Page.page 0 := by decide

/-- 位置 1、2、3 全部为补白 -/
theorem short_rest_are_blank :
    (placedAt cfgShort 1 1 (by decide)).page = Page.blank ∧
    (placedAt cfgShort 1 2 (by decide)).page = Page.blank ∧
    (placedAt cfgShort 1 3 (by decide)).page = Page.blank := by decide

/-- 补白全部在第 0 帖（唯一一帖） -/
theorem short_blanks_in_single_signature :
    (placedAt cfgShort 1 1 (by decide)).signature = 0 ∧
    (placedAt cfgShort 1 2 (by decide)).signature = 0 ∧
    (placedAt cfgShort 1 3 (by decide)).signature = 0 := by decide

/-- 补白数为 3，且严格排在正文（位置 0）之后 -/
theorem short_pad_len : padLen 1 cfgShort.sigSize cfgShort.sigSize_pos = 3 := by
  decide

/- ===== 场景二：页数刚好填满书帖 ===== -/

/-- 每帖 4 页，8 页正文恰好两帖，补白为 0 -/
theorem exact_fill_no_padding :
    padLen 8 cfgShort.sigSize cfgShort.sigSize_pos = 0 := by decide

/-- 总版位等于正文页数，没有多余补白版位 -/
theorem exact_fill_total_eq_pages :
    totalPositions 8 cfgShort.sigSize cfgShort.sigSize_pos = 8 := by decide

/-- 填满时每一个版位都是正文页，末位（7）仍是正文而非补白 -/
theorem exact_fill_last_is_content :
    (placedAt cfgShort 8 7 (by decide)).page = Page.page 7 := by decide

/-- 填满工单恰好 2 个书帖 -/
theorem exact_fill_two_signatures :
    numSignatures 8 cfgShort.sigSize cfgShort.sigSize_pos = 2 := by decide

/- ===== 场景三：长边 / 短边翻转命令相反 ===== -/

/-- 四个基础朝向上两条翻转命令都不相同 -/
theorem flip_commands_opposite :
    (flipTransform .longEdge .up ≠ flipTransform .shortEdge .up) ∧
    (flipTransform .longEdge .right ≠ flipTransform .shortEdge .right) ∧
    (flipTransform .longEdge .down ≠ flipTransform .shortEdge .down) ∧
    (flipTransform .longEdge .left ≠ flipTransform .shortEdge .left) := by
  decide

/-- 具体对比：朝上的版位，长边翻后仍朝上，短边翻后朝下 -/
theorem flip_up_concrete :
    flipTransform .longEdge .up = .up ∧
    flipTransform .shortEdge .up = .down := by decide

/-- 同一版位（位置 0）在两种翻转配置下加工朝向不同 -/
theorem configs_produce_different_orientation :
    (placedAt cfgShort 1 0 (by decide)).orient ≠
    (placedAt cfgLong 1 0 (by decide)).orient := by decide

/- ===== 场景四：最后一次送纸确认丢失 ===== -/

/-- 4 页工单共 1 张整纸 -/
theorem lost_confirm_total_sheets : totalSheets cfgShort 4 = 1 := by decide

/-- 机器确认那唯一一张整纸 -/
def pressFull : PressState := confirmSheet (mkPress cfgShort 4)

theorem pressFull_confirmed : pressFull.confirmedSheets = 1 := by decide

/-- 确认丢失：回退到 0 张已确认 -/
def pressRolledBack : PressState :=
  ⟨pressFull.pages, pressFull.frozenConfig, 0, Nat.zero_le _⟩

theorem rolled_back_zero : pressRolledBack.confirmedSheets = 0 := by decide

/-- 恢复点从 4 回退到 0：恰好重做丢失的那一张整纸（4 个版位） -/
theorem lost_confirm_resume_rollback :
    resumePosition pressRolledBack = 0 ∧
    resumePosition pressFull = 4 ∧
    resumePosition pressFull - resumePosition pressRolledBack = 4 := by decide

/-- 回退后恢复点对齐整纸边界，不会从半张纸中途恢复 -/
theorem rolled_back_on_boundary : resumePosition pressRolledBack % 4 = 0 := by
  decide

/-- 通用结论：任意非零确认状态丢失最后一次确认，恢复点恰好回退 4 -/
theorem generic_lost_confirmation (st : PressState) (h : 0 < st.confirmedSheets) :
    let rolledBack : PressState :=
      ⟨st.pages, st.frozenConfig, st.confirmedSheets - 1,
        Nat.le_trans (Nat.sub_le _ _) st.hbound⟩
    resumePosition rolledBack = resumePosition st - 4 :=
  lost_confirmation_redoes_one_sheet st h

/-- 已确认版位的版式只由冻结配置决定：换成长边配置也不改变位置 0 的冻结记录 -/
theorem confirmed_layout_frozen :
    pressPlacedAt cfgShort cfgLong 4 1 0 (by rfl) (by decide) =
      placedAt cfgShort 4 0 (by decide) := by
  dsimp only [pressPlacedAt]
  rw [dite_eq_left (by decide)]

/- ===== 核验函数冒烟测试：定位纸面 / 方向 / 坐标 ===== -/

def placement0 : Placement := locate pressRolledBack 0 (by decide)

/-- 位置 0：第 0 帖、第 0 张纸、正面、右半，坐标 (1, 0, 0) -/
theorem placement0_detail :
    placement0.signature = 0 ∧ placement0.sheet = 0 ∧
    placement0.side = .front ∧ placement0.half = .right ∧
    placement0.coord = ⟨1, 0, 0⟩ := by decide

#eval placement0
#eval (placedAt cfgShort 1 0 (by decide))
#eval padLen 1 cfgShort.sigSize cfgShort.sigSize_pos
#eval resumePosition pressFull
#eval resumePosition pressRolledBack

end SignatureLayout.Tests
