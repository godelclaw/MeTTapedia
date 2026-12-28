import MettapediaFourColor.LocalPortTernaryThrough
import MettapediaFourColor.LocalPortSeamPocket

/-!
# Moving a corner of a boundary with any visible petals
-/
namespace FourColor.Augment.Local.Port.Wheel.MultiArc
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast RimStep PhysicalKempeBoundary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k] [NeZero s]
variable {keep : Index n → Bool} {O : Layout n s} {L : Layout n k}
  (a : Align keep O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.full
local notation "b" => boundary a geo d degree profile
local notation "E" => graph keep R d

theorem tracks : Tracks E b := by
  intro j
  obtain ⟨_,_,c⟩ := forward a geo d degree profile j
  exact ⟨off a geo d degree profile _,off a geo d degree profile _,
    (Corner.rotate R geo.triangular c).1.symm⟩

theorem inside_slots (i : Index n) (l : keep (i-1) = false) (r : keep i = false) :
    b (O.start i) = z (L.start i) ∧
    b (O.start i-1) = z (L.start i-1) ∧ b (O.start i+1) = z (L.start i+1) := by
  have prev := read a geo d degree profile l
    (Nat.sub_le (O.width (i-1)) 1)
  have eq {m : ℕ} [NeZero m] {B : Layout n m} (ord : B.Ordered) :
      B.slot (i-1) (B.width (i-1)-1) = B.start i - 1 := by
    apply eq_sub_of_add_eq
    rw [← Layout.step,Nat.sub_add_cancel (ord.positive _),ord.meet,sub_add_cancel]
  rw [eq a.order,← a.same _ l,eq a.full] at prev
  refine ⟨?_,prev,?_⟩
  · simpa [Layout.slot] using read a geo d degree profile r (Nat.zero_le _)
  simpa [Layout.slot] using read a geo d degree profile r (t := 1) (a.order.positive i)

theorem pocket (i : Index n) (l : keep (i-1) = false) (r : keep i = false)
    (five : G.degree (z (L.start i)) = 5) :
    ∃ t, Pocket E b (O.start i) t ∧ (E).Adj (b (O.start i-1)) t ∧
      (E).Adj t (b (O.start i+1)) := by
  obtain ⟨mid,prev,next⟩ := inside_slots a geo d degree profile i l r
  obtain ⟨t,P,left,right⟩ := L.pocket geo d degree profile a.full i five
  have lift {u v} (h : (puncture G d.fst).Adj u v) : (E).Adj u v :=
    ⟨fun f => h.1 (subset f),fun f => h.2.1 (subset f),h.2.2⟩
  refine ⟨t,⟨⟨fun _ h => distinct a geo d degree profile h,?_⟩,
    tracks a geo d degree profile,?_⟩,?_,?_⟩
  · rw [mid]
    exact lift P.edge
  · intro x hx
    rw [mid] at hx
    have out : x ∉ core G d.fst := by
      intro hx'
      rcases L.seam_in geo d degree profile a.full i x hx.2.2 hx' with e|e
      · exact hx.2.1 (.inr ⟨_,l,e⟩)
      exact hx.2.1 (.inr ⟨_,r,e⟩)
    rw [prev,next]
    exact P.neighbours x ⟨P.edge.1,out,hx.2.2⟩
  · rw [prev]
    exact lift left
  rw [next]
  exact lift right

end
end FourColor.Augment.Local.Port.Wheel.MultiArc
