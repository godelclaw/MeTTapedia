import MettapediaFourColor.StraightPoleBetweenLarge

/-!
# A local fee in units of one eighty-eighth
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

/-- The receiving end is first. m counts common large neighbours,
x common hexagons. The exceptional bare contribution is separate. -/
def take : Station → Station → ℕ → ℕ → ℤ
  | topSite, otherFive, m, x =>
      if m = 2 then 18 else if m + x = 2 then 35 else if m = 1 then 43 else 44
  | topSite, soleFive, _, x => 44 + 12 * (x : ℤ)
  | topSite, sixSite, m, x =>
      if m = 0 then 20 + 2 * (x : ℤ) else if m + x = 2 then 16 else 12
  | sixSite, otherFive, m, _ => if m = 1 then 10 else 0
  | sixSite, soleFive, m, x =>
      if m = 1 then 10 + 10 * (x : ℤ) else if x = 1 then 12 else 0
  | _, _, _, _ => 0

def fee (a b : Station) (m x : ℕ) := take a b m x - take b a m x

def onRim (a : Station) (l : ℕ) (b : Station) (r : ℕ) :=
  fee a b ((if l = 7 then 1 else 0) + (if r = 7 then 1 else 0))
    ((if l = 6 then 1 else 0) + (if r = 6 then 1 else 0))

def bare (G : SimpleGraph W) [G.LocallyFinite] (a : W) : ℤ :=
  if BareFive G a then 18 else 0

def onEdge (G : SimpleGraph W) [G.LocallyFinite] (a b : W) :=
  fee (station G a) (station G b) (commonTier G a b 7) (commonTier G a b 6) +
    bare G b - bare G a

def net (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∑ b ∈ G.neighborFinset a, onEdge G a b

theorem net_zero (G : SimpleGraph W) [G.LocallyFinite] : ∑ v, net G v = 0 := by
  have two (i j) : onEdge G i j = -onEdge G j i := by
    unfold onEdge fee commonTier
    rw [Finset.inter_comm (G.neighborFinset j)]
    abel
  have read (i) : net G i = ∑ j, if G.Adj i j then onEdge G i j else 0 := by
    rw [← Finset.sum_filter]
    have eq : Finset.univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
    rw [eq,net]
  have all : ∑ i, net G i = -∑ i, net G i := by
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


include geo in
theorem net_rim (d : G.Dart) (num : G.degree d.fst = n + 5) :
    net G d.fst = ∑ i : Index n,
      (onRim (station G d.fst) (rowTier R d i) (station G (places R d (i+1)))
        (rowTier R d (i+1+1)) + bare G (places R d (i+1)) - bare G d.fst) := by
  rw [net,around_sum d num geo.cyclic]
  apply Finset.sum_congr rfl
  intro i _
  rw [onEdge,two_common geo d num i,two_common geo d num i]
  rfl

end Balance

end
end FourColor.Augment.Local.Straight.Surround
