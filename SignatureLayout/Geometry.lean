/-
# 几何与方向模型

对一摞双面纸的物理要素建模：

* `Side`      —— 纸张正反面；
* `Half`      —— 中折之后的左 / 右半张；
* `Flip`      —— 翻转命令（沿长边 / 沿短边，两条互为相反的命令）；
* `Feed`      —— 正向 / 反向送纸；
* `Orientation` —— 版位上页面的四个朝向。
-/

import Init

namespace SignatureLayout

/-- 纸面：正面与反面 -/
inductive Side where
  | front
  | back
  deriving Repr, DecidableEq, BEq

/-- 中折后的半张纸：左半或右半 -/
inductive Half where
  | left
  | right
  deriving Repr, DecidableEq, BEq

/--
翻转轴命令。印刷机的两条翻转命令互为相反：

* `longEdge`  —— 沿长边翻转（翻完之后朝向旋转 180°）；
* `shortEdge` —— 沿短边翻转（翻完之后朝向竖直镜像）。
-/
inductive Flip where
  | longEdge
  | shortEdge
  deriving Repr, DecidableEq, BEq

/-- 送纸方向：正向送纸与反向送纸 -/
inductive Feed where
  | forward
  | reverse
  deriving Repr, DecidableEq, BEq

/-- 页面落在纸面上的四个朝向 -/
inductive Orientation where
  | up
  | right
  | down
  | left
  deriving Repr, DecidableEq, BEq

/-- 成品页：带页码的正文页，或末帖补白 -/
inductive Page where
  | page : Nat → Page
  | blank : Page
  deriving Repr, DecidableEq, BEq

/-- 一张纸折叠后的内部版位：哪一面 + 哪一半 -/
structure SheetSlot where
  side : Side
  half : Half
  deriving Repr, DecidableEq, BEq

/-- 成书版位：书帖内第几张纸（从 0 起）与该纸上的半区 -/
structure Slot where
  sheet : Nat
  pos   : SheetSlot
  deriving Repr, DecidableEq, BEq

attribute [ext] Slot SheetSlot

/--
平面坐标（半张纸宽为一个单位）：

* `x` —— 横向：左半 `0`，右半 `1`；
* `y` —— 纵向纸面：正面 `0`，反面 `1`；
* `z` —— 书帖内纸张层序（外帖为 `0`）。
-/
structure Coord where
  x : Nat
  y : Nat
  z : Nat
  deriving Repr, DecidableEq, BEq

/-- 旋转 180° -/
def Orientation.rot180 : Orientation → Orientation
  | .up    => .down
  | .right => .left
  | .down  => .up
  | .left  => .right

/-- 绕竖直轴镜像（沿长边翻页的几何效果） -/
def Orientation.mirrorV : Orientation → Orientation
  | .up    => .up
  | .right => .left
  | .down  => .down
  | .left  => .right

/-- 绕水平轴镜像（沿短边翻页的几何效果，与长边命令相反） -/
def Orientation.mirrorH : Orientation → Orientation
  | .up    => .down
  | .right => .right
  | .down  => .up
  | .left  => .left

/-- 一条翻转命令对朝向的作用：两条轴互相垂直，命令相反 -/
def flipTransform : Flip → Orientation → Orientation
  | .longEdge,  o => o.mirrorV
  | .shortEdge, o => o.mirrorH

/-- 送纸方向对朝向的作用：反向送纸相当于整纸旋转 180° -/
def feedRot : Feed → Orientation → Orientation
  | .forward, o => o
  | .reverse, o => o.rot180

/-- 两条翻转命令在任何朝向上都不相同（命令相反的最小事实） -/
theorem flipTransform_commands_differ (o : Orientation) :
    flipTransform .longEdge o ≠ flipTransform .shortEdge o := by
  cases o <;> decide

/-- 翻转、旋转都可逆：rot180 自逆 -/
theorem rot180_rot180 (o : Orientation) : o.rot180.rot180 = o := by
  cases o <;> rfl

/-- 镜像自逆 -/
theorem mirrorV_mirrorV (o : Orientation) : o.mirrorV.mirrorV = o := by
  cases o <;> rfl

theorem mirrorH_mirrorH (o : Orientation) : o.mirrorH.mirrorH = o := by
  cases o <;> rfl

/-- 两个镜像的复合等于旋转 180° -/
theorem mirrorV_mirrorH (o : Orientation) :
    o.mirrorV.mirrorH = o.rot180 := by
  cases o <;> rfl

/-- 印刷机配置：每帖张数（必须为正）、翻转命令、送纸方向 -/
structure Config where
  sheetsPerSig : Nat
  hn           : 0 < sheetsPerSig
  flip         : Flip
  feed         : Feed
  deriving Repr

/-- 每个书帖的成品页数：每张双面纸中折后贡献 4 页 -/
def Config.sigSize (cfg : Config) : Nat := 4 * cfg.sheetsPerSig

theorem Config.sigSize_pos (cfg : Config) : 0 < cfg.sigSize :=
  Nat.mul_pos (by decide) cfg.hn

/--
一次落版：某个成品页（或补白）在书帖中的完整位置。
-/
structure PlacedPage where
  signature : Nat
  slot      : Slot
  page      : Page
  orient    : Orientation
  deriving Repr, DecidableEq, BEq

attribute [ext] PlacedPage

/-- 核验函数的回答：纸面、方向、坐标、送纸 / 翻转状态一应俱全 -/
structure Placement where
  signature : Nat
  sheet     : Nat
  side      : Side
  half      : Half
  coord     : Coord
  page      : Nat
  orient    : Orientation
  flip      : Flip
  feed      : Feed
  deriving Repr, DecidableEq, BEq

end SignatureLayout
