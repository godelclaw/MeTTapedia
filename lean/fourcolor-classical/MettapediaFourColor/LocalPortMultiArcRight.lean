import MettapediaFourColor.LocalPortMultiArcDefect

/-!
# One opening in the right orientation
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
variable {k : ℕ} [NeZero k]
open Parallel.Ternary
variable {L : Layout 0 k}
  (a : Align held rightHand L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = 0 + 5)
  (profile : ∀ i : Index 0, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.full
local notation "b" => boundary a geo d degree profile
local notation "E" => graph held R d

local notation "P" => (fun i : Index 0 => petal R d (-i))
variable {p : V → Ink}

theorem right_word (h : Moment.Defect G d.fst (P 3) p) (ok : Vertex.Proper E p)
    {t : V} (Q : Pocket E b 2 t) : rightTest (p ∘ put 2 t b) := by
  have inj : Function.Injective P := fun _ _ e =>
    neg_injective (petal_injective R d geo.cyclic degree e)
  have left := arm_slot a geo d degree profile h 0 rfl
  have right := arm_slot a geo d degree profile h 1 rfl
  have near (j : Index 0) := arm_pin d h inj j
  have end1 : b 8 = P 4 := at_pin a geo d degree profile (i := 4) rfl
  have end2 : b 7 = P 3 := at_pin a geo d degree profile (i := 3) rfl
  refine ⟨p (P 0),p (P 1),p (b 2),arm_next geo d degree h 0,?_,?_,?_,?_,?_⟩
  · exact left 2 (by decide)
  · exact right 0 (by decide)
  · intro j hj
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact fun eq => near 0 (by decide) ((congrArg p end2).symm.trans eq)
    · exact fun eq => arm_next geo d degree h 4 ((congrArg p end1).symm.trans eq)
    · exact left 0 (by decide)
    · exact left 1 (by decide)
  · intro j hj
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact fun eq => near 1 (by decide) ((congrArg p end2).symm.trans eq)
    · exact right 1 (by decide)
    · exact right 2 (by decide)
    · exact right 3 (by decide)
  intro j hj
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl|rfl|rfl
  · exact ok (Q.ring 1)
  · exact (ok Q.edge).symm
  exact (ok (Q.ring 2)).symm

theorem right_colour (five : G.degree (z (L.start 1)) = 5)
    (cut : Divides E b) (h : Moment.Defect G d.fst (P 3) p) :
    ∃ full : G.Coloring Color, ∃ q, Vertex.Proper E q ∧
      ∀ v, ¬ hidden held R d v → palette (full v) = q v := by
  have hp : Vertex.Proper E p := h.outside
    (show hidden held R d d.fst from .inl rfl) (fun _ _ => rfl)
  obtain ⟨t,Q,left,right⟩ := pocket a geo d degree profile 1 rfl rfl five
  have outside := restrict hp (b 2)
  have legal : Proper (p ∘ put 2 t b) := fun j => outside (Q.outside left right j)
  obtain ⟨q,hq,fit⟩ := (can_reach cut).mp
    (Q.can.mp ((can_reach (Q.move cut)).mp ⟨p,outside,
      right_via _ legal (right_word a geo d degree profile h hp Q)⟩))
  obtain ⟨field,agree⟩ := restore a geo d degree profile hq fit
  exact ⟨field,q,hq,agree⟩

end
end FourColor.Augment.Local.Port.Wheel.MultiArc
