import MettapediaFourColor.StraightPoleLeafPrices

/-!
# Payments along actual shared edges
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

open Port.Dual.Moment Fin.NatCast

open EndCount

namespace LeafPay

def Lone (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∀ x, G.Adj p x → G.degree x ≠ 5

def tag (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Fin 3 :=
  if G.degree p = 5 then (if Lone G p then 1 else 2) else 0

def Bump (G : SimpleGraph W) [G.LocallyFinite] (p a : W) :=
  ∃ x, G.Adj p x ∧ G.Adj a x ∧ G.degree x = 5

/-- Two triangular faces at ab, seen from p. -/
structure Across (G : SimpleGraph W) (p a b t : W) : Prop where
  edge : G.Adj a b
  near : G.Adj p b
  outer : G.Adj a t
  far : G.Adj b t
  ne : p ≠ t

def Double (G : SimpleGraph W) [G.LocallyFinite] (p a : W) :=
  ∃ x y, G.Adj p x ∧ G.Adj a x ∧ G.Adj p y ∧ G.Adj a y ∧
    x ≠ y ∧ G.degree x = 5 ∧ G.degree y = 5

def Bill (G : SimpleGraph W) [G.LocallyFinite] (p a b t : W) (n : ℕ) :=
  (Bump G p a ∧ (n = share (tag G t) ∨ (Bump G p b ∧ n = 10))) ∨
    (¬Bump G p a ∧ Bump G p b ∧ n = 15 - share (tag G t))

def Claim (G : SimpleGraph W) [G.LocallyFinite] (p a : W) (n : ℕ) :=
  (Lone G p ∧ n = 6) ∨ (Double G p a ∧ n = 10) ∨
  ∃ b t, Across G p a b t ∧ G.degree b = 7 ∧ Bill G p a b t n

/-- Charge the largest justified amount once per edge. -/
def pay (G : SimpleGraph W) [G.LocallyFinite] (p a : W) :=
  if G.degree p = 5 ∧ G.degree a = 7 then
    ((Finset.range 12).filter (Claim G p a)).sup id else 0

omit [Fintype W] in
theorem enough (dp : G.degree p = 5) (da : G.degree a = 7) {n : ℕ}
    (hn : n < 12) (bill : Claim G p a n) : n ≤ pay G p a := by
  simp only [pay,dp,da,and_self,↓reduceIte]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,bill⟩)

omit [Fintype W] in
theorem nonzero : tag G p ≠ 0 ↔ G.degree p = 5 := by
  by_cases h : G.degree p = 5
  · by_cases s : Lone G p <;> simp [tag,h,s]
  simp [tag,h]

omit [Fintype W] in
theorem busy (dp : G.degree p = 5) (b : Bump G p a) : tag G p = 2 := by
  obtain ⟨x,px,_,dx⟩ := b
  have n : ¬ Lone G p := fun l => l x px dx
  simp [tag,dp,n]

theorem share_bounds (i) : 4 ≤ share i ∧ share i ≤ 10 := by
  fin_cases i <;> decide

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
