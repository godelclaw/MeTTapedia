import MettapediaFourColor.StraightPoleNineLargeGain

/-!
# An edge account with no direct payments between large vertices
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel Parallel Ternary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Pay
open Station
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {n : ℕ} [Fintype W] (geo : WheelGeometricDomain.Data R) {v : W}

/-- A row has one entry for each unordered pair of flanking degrees.
The last category includes all degrees above six. -/
structure RowFee where
  ff : ℤ
  fx : ℤ
  fa : ℤ
  xx : ℤ
  xa : ℤ
  aa : ℤ

/-- Here m counts large flanks, x counts flanks of degree six. -/
def RowFee.atPair (r : RowFee) (m x : ℕ) : ℤ :=
  if m = 2 then r.aa
  else if m = 1 then (if x = 1 then r.xa else r.fa)
  else if x = 2 then r.xx else if x = 1 then r.fx else r.ff

/-- The receiving vertex is either large or a six. No charge passes
directly from one large vertex to another. -/
structure Account where
  unit : ℤ
  unshared : RowFee
  shared : RowFee
  fromSix : RowFee
  toSix : RowFee
  bare : ℤ

def coin : Account :=
  ⟨36, ⟨18,17,18,18,18,18⟩, ⟨18,15,15,4,12,8⟩,
    ⟨18,14,7,10,7,14⟩, ⟨0,5,9,0,14,8⟩, 8⟩

namespace Account
variable (c : Account)

def collect : Station → Station → ℕ → ℕ → ℤ
  | topSite, soleFive => c.unshared.atPair
  | topSite, otherFive => c.shared.atPair
  | topSite, sixSite => c.fromSix.atPair
  | sixSite, soleFive | sixSite, otherFive => c.toSix.atPair
  | _, _ => fun _ _ => 0

def fee (a b : Station) (m x : ℕ) := c.collect a b m x - c.collect b a m x

def onRim (a : Station) (l : ℕ) (b : Station) (r : ℕ) :=
  c.fee a b ((if l = 7 then 1 else 0) + (if r = 7 then 1 else 0))
    ((if l = 6 then 1 else 0) + (if r = 6 then 1 else 0))

def extra (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  if BareFive G p then c.bare else 0

def onEdge (G : SimpleGraph W) [G.LocallyFinite] (a b : W) :=
  c.fee (station G a) (station G b) (commonTier G a b 7) (commonTier G a b 6) +
    c.extra G b - c.extra G a

def net (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∑ b ∈ G.neighborFinset a, c.onEdge G a b

theorem net_zero (G : SimpleGraph W) [G.LocallyFinite] : ∑ v, c.net G v = 0 := by
  have two (i j) : c.onEdge G i j = -c.onEdge G j i := by
    unfold onEdge fee commonTier
    rw [Finset.inter_comm (G.neighborFinset j)]
    abel
  have read (i) : c.net G i = ∑ j, if G.Adj i j then c.onEdge G i j else 0 := by
    rw [← Finset.sum_filter]
    have eq : Finset.univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
    rw [eq,net]
  have all : ∑ i, c.net G i = -∑ i, c.net G i := by
    simp only [read]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [two j i,adj_comm]
    split
    · rfl
    · exact neg_zero.symm
  omega


omit [Fintype W] in
include geo in
theorem net_rim [Finite W] (d : G.Dart) (num : G.degree d.fst = n + 5) :
    c.net G d.fst = ∑ i : Index n,
      (c.onRim (station G d.fst) (rowTier R d i) (station G (places R d (i+1)))
        (rowTier R d (i+1+1)) + c.extra G (places R d (i+1)) - c.extra G d.fst) := by
  let := Fintype.ofFinite W
  rw [net,around_sum d num geo.cyclic]
  apply Finset.sum_congr rfl
  intro i _
  rw [onEdge,two_common geo d num i,two_common geo d num i]
  rfl

include geo in
theorem extra_zero (h : Guards R) (d : G.Dart) (l : G.degree d.fst ≠ 6) (i : Index n) :
    c.extra G (places R d i) = 0 := by
  have t := Balance.no_bare_at_low geo h d l i
  simp only [Balance.bare] at t
  unfold extra
  split_ifs at * <;> first | rfl | omega

/-- The six treats an unshared and a shared pentagon identically.
The upper bound is exact for every possible assignment of these types. -/
def quote (a : Station) (f : Index n → ℕ) (i : Index n) :=
  c.onRim a (f i) (Balance.guess (f (i+1))) (f (i+1+1))

theorem low_read (a p y q : Station) (small : a ≠ topSite) :
    c.onRim a (tier p) y (tier q) =
      c.onRim a (tier p) (Balance.guess (tier y)) (tier q) := by
  cases a <;> cases y <;> first | rfl | exact absurd rfl small

def bonus (f : Index 1 → ℕ) (i : Index 1) : ℤ :=
  if Balance.possibleBare f i = 0 then 0 else c.bare

include geo in
theorem upper_extra (pos : 0 ≤ c.bare) (h : Guards R) (d : G.Dart)
    (num : G.degree d.fst = 6) (i : Index 1) :
    c.extra G (places R d (i+1)) ≤ c.bonus (rowTier R d) i := by
  have b := Balance.bare_place geo h d num i
  unfold Balance.bare at b
  unfold extra bonus
  split_ifs at * <;> omega

end Account

end Pay
end
end FourColor.Augment.Local.Straight.Surround
