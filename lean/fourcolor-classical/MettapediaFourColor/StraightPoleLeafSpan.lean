import MettapediaFourColor.StraightPoleLeafDivide

/-!
# Three lower bounds around a pentagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

open EndCount

namespace LeafPay

def Clean (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∀ x, G.Adj p x → G.degree x = 5 ∨ G.degree x = 7

def Triangle (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∃ x y, G.Adj p x ∧ G.Adj p y ∧ G.Adj x y ∧ G.degree x = 5 ∧ G.degree y = 5

def credit (G : SimpleGraph W) [G.LocallyFinite] (p : W) : ℕ :=
  if Clean G p then (if Triangle G p then 19 else 30) else 0

def paid (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∑ a ∈ G.neighborFinset p, pay G p a

include geo in
theorem front_four (dp : G.degree p = 5) (pb : G.Adj p b) (ab : G.Adj a b)
    (da : G.degree a = 7) (db : G.degree b = 7) (front : Bump G p a) :
    4 ≤ pay G p a := by
  obtain ⟨t,cross⟩ := outside geo ab pb da
  have bounds := share_bounds (tag G t)
  exact le_trans bounds.1 (enough dp da (by omega)
    (.inr (.inr ⟨b,t,cross,db,.inl ⟨front,.inl rfl⟩⟩)))

include geo in
theorem span (dp : G.degree p = 5) (pa : G.Adj p a) (pb : G.Adj p b)
    (ab : G.Adj a b) (da : G.degree a = 7) (db : G.degree b = 7)
    (front : Bump G p a) : 15 ≤ pay G p a + pay G p b ∧
      (Bump G p b → 20 ≤ pay G p a + pay G p b) := by
  have div := divide geo dp pa pb ab da db front
  by_cases h : Bump G p b <;> simp [h] at div ⊢ <;> omega

omit [Finite W] in
theorem solo (dp : G.degree p = 5) (clean : Clean G p) (lone : Lone G p) :
    30 ≤ paid G p := by
  calc
    30 = ∑ _x ∈ G.neighborFinset p, 6 := by simp [dp]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      have px := (G.mem_neighborFinset _ _).mp hx
      exact enough dp ((clean _ px).resolve_left (lone x px)) (by decide)
        (.inl ⟨lone,rfl⟩)

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
