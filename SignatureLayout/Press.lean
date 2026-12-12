/-
# 印刷机状态、整纸确认、断点续印与成品核验

## 整纸确认模型

机器一次确认必须以**整张双面纸**为单位：每张贴 4 个版位，故全局第 `j`
张纸覆盖阅读位置 `4·j .. 4·j+3`。机器状态只记录「已确认整纸数」
`confirmedSheets`：

* 暂停换纸后续印，从第 `confirmedSheets` 张纸重新开始——已确认整纸
  一张都不会重印（`resume_starts_after_confirmed`）；
* 已确认书帖的版式由开印时的冻结配置 `frozenConfig` 决定，换纸后即便
  操作员翻转 / 送纸设置改变，已确认落版记录逐位不变
  （`confirmed_layout_immutable`）。

## 核验函数

`locate` 给定一个合法成品位置与机器状态，返回纸面、方向与三维坐标：
`x` 半张（左 0 / 右 1）、`y` 纸面（正面 0 / 反面 1）、`z` 帖内纸层。
-/

import SignatureLayout.Signature

namespace SignatureLayout

open Orientation

/-- 半张到横向坐标：左半 0，右半 1 -/
def Half.toX : Half → Nat
  | .left  => 0
  | .right => 1

/-- 纸面到纵向坐标：正面 0，反面 1 -/
def Side.toY : Side → Nat
  | .front => 0
  | .back  => 1

/-- 由折叠半区构造三维坐标 -/
def coordOf (sheet : Nat) (pos : SheetSlot) : Coord :=
  ⟨pos.half.toX, pos.side.toY, sheet⟩

/-- 每个书帖占多少整张纸 -/
def Config.sheetsPerSignature (cfg : Config) : Nat := cfg.sheetsPerSig

/-- 工单需要的整纸总数（总版位数 / 4，必为整数） -/
def totalSheets (cfg : Config) (m : Nat) : Nat :=
  totalPositions m cfg.sigSize cfg.sigSize_pos / 4

/-- 整除的传递性（核心库无 `dvd_trans` 名称，直接由倍数构造） -/
theorem four_dvd_trans (cfg : Config) (m : Nat) :
    4 ∣ totalPositions m cfg.sigSize cfg.sigSize_pos := by
  let T := totalPositions m cfg.sigSize cfg.sigSize_pos
  have hs : cfg.sigSize ∣ T := total_div_sigSize m cfg.sigSize cfg.sigSize_pos
  have hmain : ∀ (t : Nat), cfg.sigSize ∣ t → 4 ∣ t := by
    intro t ht
    have he : ∃ n, t = cfg.sigSize * n := ht
    match he with
    | ⟨n, hn⟩ =>
      have h4s : cfg.sigSize = 4 * cfg.sheetsPerSig := rfl
      refine ⟨cfg.sheetsPerSig * n, ?_⟩
      calc
        t = cfg.sigSize * n := hn
        _ = (4 * cfg.sheetsPerSig) * n := by rw [h4s]
        _ = 4 * (cfg.sheetsPerSig * n) := by rw [Nat.mul_assoc]
  exact hmain T hs
theorem totalPositions_eq_four_sheets (cfg : Config) (m : Nat) :
    totalPositions m cfg.sigSize cfg.sigSize_pos = 4 * totalSheets cfg m := by
  dsimp only [totalSheets]
  let T := totalPositions m cfg.sigSize cfg.sigSize_pos
  have h4 : 4 ∣ T := four_dvd_trans cfg m
  have : T / 4 * 4 = T := Nat.div_mul_cancel h4
  have hcomm : T / 4 * 4 = 4 * (T / 4) := Nat.mul_comm _ _
  rw [hcomm] at this
  exact this.symm

theorem totalSheets_pos (cfg : Config) (m : Nat) (hm : 0 < m) :
    0 < totalSheets cfg m := by
  have hle : m ≤ totalPositions m cfg.sigSize cfg.sigSize_pos :=
    m_le_total m cfg.sigSize cfg.sigSize_pos
  have hT : 0 < totalPositions m cfg.sigSize cfg.sigSize_pos :=
    Nat.lt_of_lt_of_le hm hle
  have h4 : totalPositions m cfg.sigSize cfg.sigSize_pos =
      4 * totalSheets cfg m := totalPositions_eq_four_sheets cfg m
  rw [h4] at hT
  omega

/--
机器状态：

* `pages`        —— 工单正文页数；
* `frozenConfig` —— 开印时冻结的配置（决定已确认版式，不可事后更改）；
* `confirmedSheets` —— 已确认的整纸数（暂停换纸的唯一进度依据）。
-/
structure PressState where
  pages            : Nat
  frozenConfig     : Config
  confirmedSheets  : Nat
  hbound           : confirmedSheets ≤ totalSheets frozenConfig pages
  deriving Repr

/-- 开印：零张整纸得到确认 -/
def mkPress (cfg : Config) (m : Nat) : PressState :=
  ⟨m, cfg, 0, Nat.zero_le _⟩

/-- 已确认整纸的边界版位：前 `4·j` 个版位已不可变 -/
def confirmedPosition (st : PressState) : Nat := 4 * st.confirmedSheets

/--
断点续印的恢复位置 = 已确认边界。机器从该版位重新喂纸，
此前的整纸一张都不会重做。
-/
def resumePosition (st : PressState) : Nat := confirmedPosition st

/-- 确认下一张整纸（喂纸成功后调用）；全部确认完则保持状态不变 -/
def confirmSheet (st : PressState) : PressState :=
  if h : st.confirmedSheets < totalSheets st.frozenConfig st.pages then
    ⟨st.pages, st.frozenConfig, st.confirmedSheets + 1, by omega⟩
  else
    st

theorem confirmSheet_mono (st : PressState) :
    (confirmSheet st).confirmedSheets = st.confirmedSheets ∨
    (confirmSheet st).confirmedSheets = st.confirmedSheets + 1 := by
  dsimp only [confirmSheet]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- 一张整纸上四个版位的落版记录（由冻结配置决定） -/
def sheetLayout (cfg : Config) (m j : Nat)
    (hj : 4 * j < totalPositions m cfg.sigSize cfg.sigSize_pos) :
    PlacedPage × PlacedPage × PlacedPage × PlacedPage :=
  have h0 : 4 * j < totalPositions m cfg.sigSize cfg.sigSize_pos := hj
  let T := totalPositions m cfg.sigSize cfg.sigSize_pos
  have hdiv : 4 ∣ T := four_dvd_trans cfg m
  have hT4 : T / 4 * 4 = T := Nat.div_mul_cancel hdiv
  have hT : T = 4 * (T / 4) := by
    have hc : T / 4 * 4 = 4 * (T / 4) := Nat.mul_comm _ _
    exact (Eq.trans hc.symm hT4).symm
  have h3 : 4 * j + 3 < T := by
    rw [hT]; omega
  ( placedAt cfg m (4 * j) h0,
    placedAt cfg m (4 * j + 1) (by omega),
    placedAt cfg m (4 * j + 2) (by omega),
    placedAt cfg m (4 * j + 3) h3 )

/--
**续印只重做未确认整纸**：设暂停时已确认 `c` 张，则从边界 `4·c` 恢复。
任何已确认纸张 `j < c` 的四个版位都严格位于恢复点之前，不会被重印。
-/
theorem resume_skips_confirmed (st : PressState) (j : Nat)
    (hj : j < st.confirmedSheets) :
    4 * j + 3 < resumePosition st := by
  dsimp only [resumePosition, confirmedPosition]
  omega

/-- 续印起点仍是工单内的合法版位（除非整单已全部确认） -/
theorem resume_position_valid (st : PressState)
    (h : st.confirmedSheets < totalSheets st.frozenConfig st.pages) :
    resumePosition st <
      totalPositions st.pages st.frozenConfig.sigSize
        st.frozenConfig.sigSize_pos := by
  dsimp only [resumePosition, confirmedPosition]
  rw [totalPositions_eq_four_sheets st.frozenConfig st.pages]
  omega

/-- 续印起点恰好对齐整张纸边界（不会从半张纸中途恢复） -/
theorem resume_on_sheet_boundary (st : PressState) :
    resumePosition st % 4 = 0 := by
  dsimp only [resumePosition, confirmedPosition]
  omega

/--
机器实际采用的落版规则：已确认边界 `p < 4·c` 之内一律用**冻结配置**，
只有未确认版位才可能改用操作员换纸后的新配置 `newCfg`。
新配置只允许改变翻转 / 送纸，帖长（每帖张数）必须保持不变。
-/
def pressPlacedAt (frozen newCfg : Config) (m c p : Nat)
    (hsize : newCfg.sigSize = frozen.sigSize)
    (hp : p < totalPositions m frozen.sigSize frozen.sigSize_pos) : PlacedPage :=
  if h : p < 4 * c then
    placedAt frozen m p hp
  else
    have htot : totalPositions m newCfg.sigSize newCfg.sigSize_pos =
        totalPositions m frozen.sigSize frozen.sigSize_pos := by
      congr 1 <;> exact hsize
    have hp' : p < totalPositions m newCfg.sigSize newCfg.sigSize_pos :=
      htot ▸ hp
    placedAt newCfg m p hp'

/--
**已确认版式不因新设置而改变**：在任何已确认版位 `p < 4·c` 上，
机器实际产出的记录恒等于冻结配置的记录，与新配置 `newCfg` 完全无关。
把 `newCfg` 换成任意 `newCfg2`（帖长相同），该版位结果都相同。
-/
theorem confirmed_layout_immutable (frozen newCfg newCfg2 : Config) (m c p : Nat)
    (hsize1 : newCfg.sigSize = frozen.sigSize)
    (hsize2 : newCfg2.sigSize = frozen.sigSize)
    (hp : p < totalPositions m frozen.sigSize frozen.sigSize_pos)
    (hconf : p < 4 * c) :
    pressPlacedAt frozen newCfg m c p hsize1 hp =
      pressPlacedAt frozen newCfg2 m c p hsize2 hp := by
  dsimp only [pressPlacedAt]
  rw [dite_eq_left hconf, dite_eq_left hconf]

/-- 冻结配置的落版记录只依赖配置本身：同一冻结配置在任何时刻结果一致 -/
theorem placedAt_deterministic (cfg : Config) (m p : Nat)
    (hp1 hp2 : p < totalPositions m cfg.sigSize cfg.sigSize_pos) :
    placedAt cfg m p hp1 = placedAt cfg m p hp2 := rfl

/-- 未确认版位才会采用新设置：恢复点之后的记录取自 `newCfg` -/
theorem unconfirmed_uses_new_config (frozen newCfg : Config) (m c p : Nat)
    (hsize : newCfg.sigSize = frozen.sigSize)
    (hp : p < totalPositions m frozen.sigSize frozen.sigSize_pos)
    (hnew : 4 * c ≤ p) :
    pressPlacedAt frozen newCfg m c p hsize hp =
      placedAt newCfg m p (by
        have htot : totalPositions m newCfg.sigSize newCfg.sigSize_pos =
            totalPositions m frozen.sigSize frozen.sigSize_pos := by
          congr 1 <;> exact hsize
        exact htot ▸ hp) := by
  dsimp only [pressPlacedAt]
  rw [dite_eq_right (by omega)]

/--
未确认版位才允许受新设置影响：恢复点之后的第一张纸编号就是
`confirmedSheets`，即已确认整纸一张都不重做。
-/
theorem resume_first_unconfirmed_sheet (st : PressState) :
    resumePosition st / 4 = st.confirmedSheets := by
  dsimp only [resumePosition, confirmedPosition]
  omega

/-- 全部整纸确认后，恢复点等于工单总版位数（没有剩余工作） -/
theorem resume_at_end_when_all_confirmed (st : PressState)
    (h : st.confirmedSheets = totalSheets st.frozenConfig st.pages) :
    resumePosition st =
      totalPositions st.pages st.frozenConfig.sigSize
        st.frozenConfig.sigSize_pos := by
  dsimp only [resumePosition, confirmedPosition]
  have h4 : 4 * st.confirmedSheets =
      totalPositions st.pages st.frozenConfig.sigSize
        st.frozenConfig.sigSize_pos := by
    rw [h, totalPositions_eq_four_sheets st.frozenConfig st.pages]
  exact h4

/-- 最后一次送纸确认丢失：回退一张整纸，恰好只重做那一张未确认纸 -/
theorem lost_confirmation_redoes_one_sheet (st : PressState)
    (h : 0 < st.confirmedSheets) :
    let rolledBack : PressState :=
      ⟨st.pages, st.frozenConfig, st.confirmedSheets - 1,
        Nat.le_trans (Nat.sub_le _ _) st.hbound⟩
    resumePosition rolledBack = resumePosition st - 4 := by
  dsimp only [resumePosition, confirmedPosition]
  omega

/-- 成品核验：给定合法成品位置，定位纸面、方向、坐标与工艺状态 -/
def locate (st : PressState) (p : Nat)
    (hp : p < totalPositions st.pages st.frozenConfig.sigSize
      st.frozenConfig.sigSize_pos) : Placement :=
  let cfg := st.frozenConfig
  let pp := placedAt cfg st.pages p hp
  let pageNum : Nat :=
    match pp.page with
    | .page i => i
    | .blank  => 0
  ⟨pp.signature, pp.slot.sheet, pp.slot.pos.side, pp.slot.pos.half,
    coordOf pp.slot.sheet pp.slot.pos, pageNum, pp.orient, cfg.flip, cfg.feed⟩

/-- 核验坐标与版位半区一致：x 反映半张、y 反映纸面、z 反映纸层 -/
theorem locate_coord (st : PressState) (p : Nat)
    (hp : p < totalPositions st.pages st.frozenConfig.sigSize
      st.frozenConfig.sigSize_pos) :
    let pl := locate st p hp
    pl.coord = coordOf (placedAt st.frozenConfig st.pages p hp).slot.sheet
      (placedAt st.frozenConfig st.pages p hp).slot.pos := by
  dsimp only [locate, coordOf]
  <;> rfl

/-- 核验回答中的纸面 / 半张与落版记录一致 -/
theorem locate_side_half (st : PressState) (p : Nat)
    (hp : p < totalPositions st.pages st.frozenConfig.sigSize
      st.frozenConfig.sigSize_pos) :
    (locate st p hp).side =
      (placedAt st.frozenConfig st.pages p hp).slot.pos.side ∧
    (locate st p hp).half =
      (placedAt st.frozenConfig st.pages p hp).slot.pos.half := by
  dsimp only [locate]
  exact ⟨rfl, rfl⟩

/-- 核验回答的朝向就是冻结配置下该版位的工艺朝向 -/
theorem locate_orient (st : PressState) (p : Nat)
    (hp : p < totalPositions st.pages st.frozenConfig.sigSize
      st.frozenConfig.sigSize_pos) :
    (locate st p hp).orient =
      (placedAt st.frozenConfig st.pages p hp).orient := by
  dsimp only [locate]
  <;> rfl

/-- 正文成品页核验出的页码即其全局页码；补白页报告占位页码 0 -/
theorem locate_page_content (st : PressState) (p : Nat)
    (hp : p < totalPositions st.pages st.frozenConfig.sigSize
      st.frozenConfig.sigSize_pos) (hpm : p < st.pages) :
    (locate st p hp).page = p := by
  dsimp only [locate]
  have hpc : (placedAt st.frozenConfig st.pages p hp).page = Page.page p :=
    placedAt_page_content st.frozenConfig st.pages p hp hpm
  rw [hpc]

end SignatureLayout
