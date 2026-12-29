import MettapediaFourColor.StraightBranchReliefEuler
import MettapediaFourColor.StraightBranchBorderEuler

/-!
# The two charges on a seven to eight-plus edge
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Mix
open Port.Height.Flood

def Tall (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Prop :=
  ∃ h, G.Adj p h ∧ 8 ≤ G.degree h

def Seven (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Prop :=
  ∃ h, G.Adj p h ∧ G.degree h = 7

def facing (G : SimpleGraph W) [G.LocallyFinite] (p h g : W) : ℕ :=
  (if Bump G p h then 2 else 0) + (if Bump G p g then 1 else 0)

def Active (G : SimpleGraph W) [G.LocallyFinite] (p h g : W) : Prop :=
  G.degree p = 5 ∧ G.degree h = 7 ∧ 8 ≤ G.degree g ∧ G.Adj p g ∧ Double G h g

def tollAt (G : SimpleGraph W) [G.LocallyFinite] (p h g : W) :=
  if Active G p h g then facing G p h g else 0

def tollTo (G : SimpleGraph W) [G.LocallyFinite] (p h : W) :=
  ∑ g ∈ G.neighborFinset h, tollAt G p h g

def dues (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∑ h ∈ G.neighborFinset p, tollTo G p h

def Mark (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  Tall G p ∧ Seven G p ∧ (Triangle G p ∨ 0 < dues G p)

def marks (G : SimpleGraph W) [G.LocallyFinite] := (Fives G).filter (Mark G)

def fee (G : SimpleGraph W) [G.LocallyFinite] (p h : W) :=
  if G.degree h = 7 then bill G p h
  else if G.degree h = 6 ∧ ¬ Tall G p then (if G.degree p = 5 then 6 else 0)
  else Relief.invoiceAt G p h

def sent (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∑ h ∈ G.neighborFinset p, fee G p h

def pass (R : Data G) (g h : W) : ℕ := if Relief.Passage R g h then 1 else 0

def crossing (R : Data G) (h g : W) : ℕ :=
  if G.degree h = 7 ∧ 8 ≤ G.degree g then post G h g + pass R g h else 0

def cost (R : Data G) (h p : W) : ℤ :=
  (fee G p h : ℤ) + (post G p h : ℤ) - post G h p + pass R p h - pass R h p

/-- Withdraw the two cross-receipts, one at the seven and one at the larger hub. -/
def load (R : Data G) (h : W) : ℤ :=
  ∑ p ∈ G.neighborFinset h, (cost R h p -
    (if G.degree h = 7 then pass R p h else 0 : ℕ) -
    (if 8 ≤ G.degree h then post G p h else 0 : ℕ))

omit [Fintype W] in
theorem no_dues (off : ¬ Tall G p ∨ ¬ Seven G p) : dues G p = 0 := by
  apply Finset.sum_eq_zero
  intro h mh
  apply Finset.sum_eq_zero
  intro g _
  have no : ¬ Active G p h g := by
    rintro ⟨_, dh, dg, pg, _⟩
    exact off.elim (fun a => a ⟨g, pg, dg⟩)
      (fun a => a ⟨h, (G.mem_neighborFinset _ _).mp mh, dh⟩)
  simp [tollAt, no]

end Mix

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
