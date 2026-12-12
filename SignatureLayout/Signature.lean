/-
# 书帖版式：页码分配、朝向与三大正确性性质

把 `M` 个正文页（编号 `0 .. M-1`）按每帖 `S = 4N` 页铺版：

1. **翻阅连续**：每个书帖的成品页按阅读次序页码连续（补白段除外）；
2. **原页唯一**：每个正文页恰好出现在一个版位上，版位两两不同；
3. **补白收尾**：补白只出现在最后一个书帖，且全部位于该帖正文之后。
-/

import SignatureLayout.Folding

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SignatureLayout

open Orientation

/-- 版位的基础朝向（施加翻转 / 送纸工艺之前） -/
def baseOrientation : Fin 4 → Orientation
  | 0 => .up     -- 正面右半
  | 1 => .left   -- 反面左半
  | 2 => .right  -- 反面右半
  | 3 => .down   -- 正面左半

/-- 送纸 + 翻转工艺对朝向的总作用 -/
def Config.processOrientation (cfg : Config) (q : Fin 4) : Orientation :=
  feedRot cfg.feed (flipTransform cfg.flip (baseOrientation q))

/--
全局阅读位置 `p` 上的成品页。
`p < M` 为正文页，`M ≤ p` 为补白（只会在末帖出现）。
-/
def pageAt (m p : Nat) : Page :=
  if h : p < m then .page p else .blank

/-- 帖长 `S` 下，凑齐整帖所需的补白数 -/
def padLen (m s : Nat) (hs : 0 < s) : Nat := (s - m % s) % s

/-- 铺版总版位数（正文 + 补白），恰为帖长的整数倍 -/
def totalPositions (m s : Nat) (hs : 0 < s) : Nat := m + padLen m s hs

/-- 书帖总数 -/
def numSignatures (m s : Nat) (hs : 0 < s) : Nat := totalPositions m s hs / s

theorem padLen_eq_zero (m s : Nat) (hs : 0 < s) (h : m % s = 0) :
    padLen m s hs = 0 := by
  unfold padLen
  rw [h, Nat.sub_zero, Nat.mod_self]

theorem padLen_eq_sub (m s : Nat) (hs : 0 < s) (h : m % s ≠ 0) :
    padLen m s hs = s - m % s := by
  unfold padLen
  have hlt : m % s < s := Nat.mod_lt m hs
  have hpos : 0 < m % s := Nat.pos_of_ne_zero h
  have hsub : 0 < s - m % s := Nat.sub_pos_of_lt hlt
  have hsub2 : s - m % s < s := Nat.sub_lt hs hpos
  simp [h, Nat.mod_eq_of_lt hsub2]

theorem padLen_lt (m s : Nat) (hs : 0 < s) : padLen m s hs < s := by
  have hmod : m % s < s := Nat.mod_lt m hs
  by_cases h : m % s = 0
  · rw [padLen_eq_zero m s hs h]
    exact hs
  · rw [padLen_eq_sub m s hs h]
    omega

theorem m_le_total (m s : Nat) (hs : 0 < s) : m ≤ totalPositions m s hs := by
  apply Nat.le_add_right

theorem total_positions_bound (m s : Nat) (hs : 0 < s) :
    totalPositions m s hs < m + s := by
  simp only [totalPositions]
  exact Nat.add_lt_add_left (padLen_lt m s hs) m

/-- 总版位数是帖长的整数倍 -/
theorem total_div_sigSize (m s : Nat) (hs : 0 < s) :
    s ∣ totalPositions m s hs := by
  have hmod : m % s < s := Nat.mod_lt m hs
  by_cases h : m % s = 0
  · unfold totalPositions
    rw [padLen_eq_zero m s hs h, Nat.add_zero]
    exact Nat.dvd_of_mod_eq_zero h
  · unfold totalPositions
    rw [padLen_eq_sub m s hs h]
    have key : m + (s - m % s) = s * (m / s + 1) := by
      have hdm : s * (m / s) + m % s = m := Nat.div_add_mod m s
      have hlt : m % s < s := hmod
      have hne : m % s ≠ 0 := h
      calc
        m + (s - m % s)
          = (s * (m / s) + m % s) + (s - m % s) := by rw [hdm]
        _ = s * (m / s) + (m % s + (s - m % s)) := by omega
        _ = s * (m / s) + s := by omega
        _ = s * (m / s) + s * 1 := by rw [Nat.mul_one]
        _ = s * (m / s + 1) := by rw [← Nat.mul_add]
    exact ⟨m / s + 1, key⟩

theorem total_eq_mul (m s : Nat) (hs : 0 < s) :
    totalPositions m s hs = numSignatures m s hs * s := by
  exact (Nat.div_mul_cancel (total_div_sigSize m s hs)).symm

/-- 帖长整除正文页数时无需补白 -/
theorem padLen_zero_of_dvd (m s : Nat) (hs : 0 < s) (h : s ∣ m) :
    padLen m s hs = 0 :=
  padLen_eq_zero m s hs (Nat.mod_eq_zero_of_dvd h)

/-- 一次落版的完整记录（列表证明用） -/
def placedAt (cfg : Config) (m p : Nat)
    (hp : p < totalPositions m cfg.sigSize cfg.sigSize_pos) : PlacedPage :=
  let s := cfg.sigSize
  let k := p / s
  let r := p % s
  let hr : r < s := Nat.mod_lt p (by exact cfg.sigSize_pos)
  ⟨k, slotAt cfg.sheetsPerSig r hr, pageAt m p,
    Config.processOrientation cfg ⟨r % 4, Nat.mod_lt r (by decide)⟩⟩

/-- 从落版记录反算全局阅读位置：书帖号 × 帖长 + 版位编码 -/
def PlacedPage.index (pp : PlacedPage) (s : Nat) : Nat :=
  pp.signature * s + pp.slot.encode

theorem placedAt_index (cfg : Config) (m p : Nat)
    (hp : p < totalPositions m cfg.sigSize cfg.sigSize_pos) :
    (placedAt cfg m p hp).index cfg.sigSize = p := by
  dsimp only [placedAt, PlacedPage.index]
  have henc : (slotAt cfg.sheetsPerSig (p % cfg.sigSize)
      (Nat.mod_lt p cfg.sigSize_pos)).encode = p % cfg.sigSize :=
    slotAt_encode cfg.sheetsPerSig (p % cfg.sigSize) (Nat.mod_lt p cfg.sigSize_pos)
  rw [henc]
  have hdm : cfg.sigSize * (p / cfg.sigSize) + p % cfg.sigSize = p :=
    Nat.div_add_mod p cfg.sigSize
  have hcomm : (p / cfg.sigSize) * cfg.sigSize =
      cfg.sigSize * (p / cfg.sigSize) := Nat.mul_comm _ _
  rw [hcomm]
  exact hdm

/-- 落版函数对阅读位置单射：不同位置产生不同落版记录 -/
theorem placedAt_injective (cfg : Config) (m : Nat) :
    ∀ (p1 p2 : Nat)
      (h1 : p1 < totalPositions m cfg.sigSize cfg.sigSize_pos)
      (h2 : p2 < totalPositions m cfg.sigSize cfg.sigSize_pos),
      placedAt cfg m p1 h1 = placedAt cfg m p2 h2 → p1 = p2 := by
  intro p1 p2 h1 h2 h
  have := congrArg (fun pp : PlacedPage => pp.index cfg.sigSize) h
  rwa [placedAt_index, placedAt_index] at this

/-- 完整铺版：按阅读次序排列的全部落版记录 -/
def layout (cfg : Config) (m : Nat) : List PlacedPage :=
  let s := cfg.sigSize
  List.ofFn fun p : Fin (totalPositions m s cfg.sigSize_pos) =>
    placedAt cfg m p (Fin.is_lt p)

theorem layout_length (cfg : Config) (m : Nat) :
    (layout cfg m).length = totalPositions m cfg.sigSize cfg.sigSize_pos := by
  simp [layout]

theorem layout_getElem? (cfg : Config) (m p : Nat)
    (hp : p < totalPositions m cfg.sigSize cfg.sigSize_pos) :
    (layout cfg m)[p]? = some (placedAt cfg m p hp) := by
  rw [layout, List.getElem?_ofFn, dite_eq_left hp]

/-- 性质一(a)：正文位置上的页码就是阅读位置本身，故翻页严格连续 -/
theorem placedAt_page_content (cfg : Config) (m p : Nat)
    (hp : p < totalPositions m cfg.sigSize cfg.sigSize_pos) (hpm : p < m) :
    (placedAt cfg m p hp).page = Page.page p := by
  simp [placedAt, pageAt, hpm]

/-- 相邻两个正文位置的页码相邻 -/
theorem pages_consecutive (cfg : Config) (m p : Nat)
    (hp : p + 1 < totalPositions m cfg.sigSize cfg.sigSize_pos) (hpm : p + 1 < m) :
    (placedAt cfg m p (by omega)).page = Page.page p ∧
    (placedAt cfg m (p + 1) hp).page = Page.page (p + 1) :=
  ⟨placedAt_page_content cfg m p (by omega) (by omega),
   placedAt_page_content cfg m (p + 1) hp hpm⟩

/-- 补白判定：位置 `p` 为补白当且仅当 `M ≤ p` -/
theorem placedAt_blank_iff (cfg : Config) (m p : Nat)
    (hp : p < totalPositions m cfg.sigSize cfg.sigSize_pos) :
    (placedAt cfg m p hp).page = Page.blank ↔ m ≤ p := by
  dsimp only [placedAt]
  unfold pageAt
  by_cases h : p < m
  · simp [h, Nat.lt_asymm h]
  · have h' : m ≤ p := Nat.le_of_not_lt h
    simp [h, h']

/-- 性质二(a)：每个正文页 `i < M` 都恰好出现（在阅读位置 `i` 上） -/
theorem content_surjective (cfg : Config) (m i : Nat) (hi : i < m) :
    ∃ (p : Nat) (hp : p < totalPositions m cfg.sigSize cfg.sigSize_pos),
      (placedAt cfg m p hp).page = Page.page i := by
  have hle : m ≤ totalPositions m cfg.sigSize cfg.sigSize_pos :=
    m_le_total m cfg.sigSize cfg.sigSize_pos
  have htot : i < totalPositions m cfg.sigSize cfg.sigSize_pos :=
    Nat.lt_of_lt_of_le hi hle
  exact ⟨i, htot, placedAt_page_content cfg m i htot hi⟩
/-- 性质二(b)：同一正文页不会出现在两个位置上 -/
theorem content_unique (cfg : Config) (m p1 p2 : Nat)
    (h1 : p1 < totalPositions m cfg.sigSize cfg.sigSize_pos)
    (h2 : p2 < totalPositions m cfg.sigSize cfg.sigSize_pos)
    (hp1 : p1 < m) (hp2 : p2 < m)
    (h : (placedAt cfg m p1 h1).page = (placedAt cfg m p2 h2).page) : p1 = p2 := by
  rw [placedAt_page_content cfg m p1 h1 hp1,
      placedAt_page_content cfg m p2 h2 hp2] at h
  injection h

/-- 性质二(c)：整份铺版的落版记录两两不同 -/
theorem layout_nodup (cfg : Config) (m : Nat) : (layout cfg m).Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj heq
  have hi' : i < totalPositions m cfg.sigSize cfg.sigSize_pos := by
    rwa [layout_length] at hi
  have hj' : j < totalPositions m cfg.sigSize cfg.sigSize_pos := by
    rwa [layout_length] at hj
  have heq' : placedAt cfg m i hi' = placedAt cfg m j hj' := by
    simpa [layout, List.getElem_ofFn] using heq
  exact placedAt_injective cfg m i j hi' hj' heq'

/-- 性质三(a)：补白不会夹在正文之间——位置越大越不可能是正文 -/
theorem content_prefix (cfg : Config) (m p1 p2 : Nat)
    (h1 : p1 < totalPositions m cfg.sigSize cfg.sigSize_pos)
    (h2 : p2 < totalPositions m cfg.sigSize cfg.sigSize_pos)
    (hle : p2 ≤ p1) (hc : (placedAt cfg m p1 h1).page ≠ Page.blank) :
    (placedAt cfg m p2 h2).page ≠ Page.blank := by
  have h1' : ¬(m ≤ p1) := by
    intro h
    exact hc ((placedAt_blank_iff cfg m p1 h1).mpr h)
  have h2' : ¬(m ≤ p2) := by omega
  intro hcontra
  exact h2' ((placedAt_blank_iff cfg m p2 h2).mp hcontra)

/-- 补白位置的算术事实：正文与补白同处最后一帖 -/
theorem blank_arithmetic (m s : Nat) (hs : 0 < s) (p : Nat)
    (h1 : m ≤ p) (h2 : p < totalPositions m s hs) :
    p / s = (totalPositions m s hs) / s - 1 ∧
    m / s = (totalPositions m s hs) / s - 1 := by
  let T : Nat := totalPositions m s hs
  by_cases hz : m % s = 0
  · -- 无补白工单：h1 与 h2 在这一支互相矛盾，由 padLen = 0 导出
    have hpad : padLen m s hs = 0 := padLen_eq_zero m s hs hz
    have hT : totalPositions m s hs = m := by
      dsimp only [totalPositions]
      rw [hpad, Nat.add_zero]
    have hcontra : p < m := by
      rw [hT] at h2
      exact h2
    exact False.elim (Nat.not_le.mpr hcontra h1)
  · -- 有补白：T = s·(m/s + 1)，且 m ≤ p < T，故 p 与 m 同帖
    have hpad : padLen m s hs = s - m % s := padLen_eq_sub m s hs hz
    have hms : s * (m / s) + m % s = m := Nat.div_add_mod m s
    have hmod : m % s < s := Nat.mod_lt m hs
    have key : T = s * (m / s + 1) := by
      dsimp only [T, totalPositions]
      rw [hpad]
      calc
        m + (s - m % s)
          = (s * (m / s) + m % s) + (s - m % s) := by rw [hms]
        _ = s * (m / s) + (m % s + (s - m % s)) := by rw [Nat.add_assoc]
        _ = s * (m / s) + s := by rw [Nat.add_sub_of_le (Nat.le_of_lt hmod)]
        _ = s * (m / s) + s * 1 := by rw [Nat.mul_one]
        _ = s * (m / s + 1) := by rw [← Nat.mul_add]
    have hTdiv : T / s = m / s + 1 := by
      rw [key, Nat.mul_div_cancel_left _ hs]
    have hlt : p < s * (m / s + 1) := by
      have : p < T := h2
      rw [key] at this
      exact this
    have hmpdiv : m / s ≤ p / s := Nat.div_le_div_right h1
    have hpmdiv : p / s ≤ m / s := by
      have hcomm : (m / s + 1) * s = s * (m / s + 1) := Nat.mul_comm _ _
      have h' : p < (m / s + 1) * s := by
        rw [hcomm]
        exact hlt
      have : p / s < m / s + 1 := (Nat.div_lt_iff_lt_mul hs).mpr h'
      omega
    have heq : p / s = m / s := Nat.le_antisymm hpmdiv hmpdiv
    have hgt0 : 0 < m / s + 1 := Nat.succ_pos _
    have hsub1 : (m / s + 1) - 1 = m / s := by omega
    have hfinal1 : p / s = T / s - 1 := by
      rw [heq, hTdiv, hsub1]
    have hfinal2 : m / s = T / s - 1 := by
      rw [hTdiv, hsub1]
    exact ⟨hfinal1, hfinal2⟩

/-- 性质三(b)：所有补白都落在最后一个书帖中（无补白时该陈述真空成立） -/
theorem blanks_in_last_signature (cfg : Config) (m p : Nat)
    (hp : p < totalPositions m cfg.sigSize cfg.sigSize_pos)
    (hb : (placedAt cfg m p hp).page = Page.blank) :
    p / cfg.sigSize = numSignatures m cfg.sigSize cfg.sigSize_pos - 1 := by
  have hge : m ≤ p := (placedAt_blank_iff cfg m p hp).mp hb
  exact (blank_arithmetic m cfg.sigSize cfg.sigSize_pos p hge hp).1

/-- 性质三(c)：末帖内补白全部排在该帖正文之后 -/
theorem blanks_after_content_in_sig (cfg : Config) (m p : Nat)
    (hp : p < totalPositions m cfg.sigSize cfg.sigSize_pos)
    (hb : (placedAt cfg m p hp).page = Page.blank) :
    m % cfg.sigSize ≤ p % cfg.sigSize := by
  have hge : m ≤ p := (placedAt_blank_iff cfg m p hp).mp hb
  have harith := blank_arithmetic m cfg.sigSize cfg.sigSize_pos p hge hp
  have hps : p / cfg.sigSize = m / cfg.sigSize :=
    Eq.trans harith.1 harith.2.symm
  have hms : cfg.sigSize * (m / cfg.sigSize) + m % cfg.sigSize = m :=
    Nat.div_add_mod m cfg.sigSize
  have hps2 : cfg.sigSize * (p / cfg.sigSize) + p % cfg.sigSize = p :=
    Nat.div_add_mod p cfg.sigSize
  have hcomm1 : cfg.sigSize * (m / cfg.sigSize) =
      (m / cfg.sigSize) * cfg.sigSize := Nat.mul_comm _ _
  have hcomm2 : cfg.sigSize * (p / cfg.sigSize) =
      (p / cfg.sigSize) * cfg.sigSize := Nat.mul_comm _ _
  have hfinal : m % cfg.sigSize ≤ p % cfg.sigSize := by
    have he1 : (m / cfg.sigSize) * cfg.sigSize + m % cfg.sigSize = m := by
      calc
        (m / cfg.sigSize) * cfg.sigSize + m % cfg.sigSize
          = cfg.sigSize * (m / cfg.sigSize) + m % cfg.sigSize := by rw [hcomm1]
        _ = m := hms
    have he2 : (p / cfg.sigSize) * cfg.sigSize + p % cfg.sigSize = p := by
      calc
        (p / cfg.sigSize) * cfg.sigSize + p % cfg.sigSize
          = cfg.sigSize * (p / cfg.sigSize) + p % cfg.sigSize := by rw [hcomm2]
        _ = p := hps2
    rw [hps] at he2
    omega
  exact hfinal

end SignatureLayout
