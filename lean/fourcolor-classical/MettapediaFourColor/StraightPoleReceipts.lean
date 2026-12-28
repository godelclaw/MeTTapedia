import MettapediaFourColor.StraightPoleViaFortyOne

/-!
# A signed transfer depending on the two ends and their two common neighbours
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

variable {c d u : W}


open Port.Wheel Parallel Ternary

inductive Station where
  | soleFive | otherFive | sixSite | topSite
  deriving DecidableEq

open Station

/-- Only a pentagon with exactly one large neighbour is called sole. -/
def station (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  if G.degree p = 5 then (if Touch G p ∧ ¬JointAt G p then soleFive else otherFive)
  else if G.degree p = 6 then sixSite else topSite

def tier : Station → ℕ
  | soleFive | otherFive => 5
  | sixSite => 6
  | topSite => 7

/-- The two last parameters count large and degree-six common neighbours.
The entry is a signed receipt. One orientation of each pair suffices. -/
def takeIn : Station → Station → ℕ → ℕ → ℤ
  | topSite, soleFive, _, x => if x = 1 then 3 else 0
  | topSite, otherFive, _, x => -(x : ℤ)
  | topSite, sixSite, m, x => -(m : ℤ) - 2 * x
  | soleFive, sixSite, m, x =>
    if m = 0 then (if x = 2 then 0 else 3 - (x : ℤ)) else if x = 1 then 1 else 0
  | otherFive, sixSite, m, _ => if m = 2 then -2 else 0
  | _, _, _, _ => 0

def receipt (a b : Station) (m x : ℕ) := takeIn a b m x - takeIn b a m x

def rimNet (a : Station) (l : ℕ) (b : Station) (r : ℕ) :=
  receipt a b ((if l = 7 then 1 else 0) + (if r = 7 then 1 else 0))
    ((if l = 6 then 1 else 0) + (if r = 6 then 1 else 0))

def payAround {n : ℕ} (a : Station) (f : Index n → Station) :=
  ∑ i, rimNet a (tier (f i)) (f (i+1)) (tier (f (i+1+1)))

def commonTier (G : SimpleGraph W) [G.LocallyFinite] (a b : W) (k : ℕ) :=
  ∑ u ∈ G.neighborFinset a ∩ G.neighborFinset b, if tier (station G u) = k then 1 else 0

def receiptOn (G : SimpleGraph W) [G.LocallyFinite] (a b : W) :=
  receipt (station G a) (station G b) (commonTier G a b 7) (commonTier G a b 6)

def proceeds (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∑ b ∈ G.neighborFinset a, receiptOn G a b

theorem proceeds_zero (G : SimpleGraph W) [G.LocallyFinite] : ∑ v, proceeds G v = 0 := by
  have two (i j) : receiptOn G i j = -receiptOn G j i := by
    unfold receiptOn receipt commonTier
    rw [Finset.inter_comm (G.neighborFinset j),neg_sub]
  have read (i) : proceeds G i = ∑ j, if G.Adj i j then receiptOn G i j else 0 := by
    rw [← Finset.sum_filter]
    have eq : Finset.univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
    rw [eq,proceeds]
  have all : ∑ i, proceeds G i = -∑ i, proceeds G i := by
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

end
end FourColor.Augment.Local.Straight.Surround
