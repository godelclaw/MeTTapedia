import MettapediaFourColor.HexTurnHalfTurn

/-!
# Only the openings where centres change need to be refilled
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Vertex.Exchange.Star.Double
open FourColor.Augment.Local.Port.Height.Flood
open FourColor.Augment.Local.Straight.Surround.Toll Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {p q : V} {z : Fin 8 → V}

variable {I : Type} {d : I → Fin 8 → V} {l r : V → F2}

def AgreeOff (D : V → Prop) (l r : V → F2) := ∀ w, ¬ D w → l w = r w

def Moving (d : I → Fin 8 → V) (l r : V → F2) (i : I) :=
  l (d i 0) ≠ r (d i 0) ∨ l (d i 1) ≠ r (d i 1)

def active (d : I → Fin 8 → V) (l r : V → F2) (i : {i // Moving d l r i}) := d i.val

theorem AgreeOff.active (a : AgreeOff (removed d) l r) :
    AgreeOff (removed (HexTurn.active d l r)) l r := by
  intro w off
  by_cases e : removed d w
  · obtain ⟨i,u⟩ := e
    have stay : ¬Moving d l r i := fun m => off ⟨⟨i,m⟩,u⟩
    rcases u with rfl|rfl
    · exact Classical.byContradiction fun t => stay (.inl t)
    exact Classical.byContradiction fun t => stay (.inr t)
  exact a w e

theorem ArrayOfPairs.active (h : ArrayOfPairs R d) (l r : V → F2) :
    ArrayOfPairs R (HexTurn.active d l r) :=
  ⟨fun i => h.chart i.val, fun _ _ n => h.free _ _ (fun e => n (Subtype.ext e))⟩

theorem active_subset (d : I → Fin 8 → V) (l r : V → F2) :
    ∀ w, removed (active d l r) w → removed d w := by
  rintro w ⟨i,h⟩
  exact ⟨i.val,h⟩

structure AlternatingChange (d : I → Fin 8 → V) (l r : V → F2) : Prop where
  fixed : AgreeOff (removed d) l r
  different : ∀ w, removed d w → l w ≠ r w
  split : ∀ i, l (d i 0) ≠ l (d i 1) ∧ r (d i 0) ≠ r (d i 1)
  band : Bands d l

variable [Finite V] (geo : WheelGeometricDomain.Data R) (h : ArrayOfPairs R d)
include geo h

theorem ArrayOfPairs.local_change (s : WeakField G l) (t : WeakField G r)
    (a : AgreeOff (removed d) l r) (i : I) (m : Moving d l r i) :
    l (d i 0) ≠ l (d i 1) ∧ r (d i 0) ≠ r (d i 1) ∧
    l (d i 0) ≠ r (d i 0) ∧ l (d i 1) ≠ r (d i 1) ∧
    l (d i 2) = l (d i 4) ∧ l (d i 2) = l (d i 6) ∧
    l (d i 5) = l (d i 7) ∧ l (d i 5) = l (d i 3) ∧ l (d i 2) ≠ l (d i 5) := by
  have v := eight geo (h.chart i) t
  obtain ⟨x,y,z,u,v',w⟩ := (h.twin geo i).outside
  rw [← a _ x,← a _ y,← a _ z,← a _ u,← a _ v',← a _ w] at v
  exact (eight geo (h.chart i) s).change v m

theorem ArrayOfPairs.changed (s : WeakField G l) (t : WeakField G r)
    (a : AgreeOff (removed d) l r) :
    AlternatingChange (HexTurn.active (HexTurn.orient d l) l r) l r := by
  have g : AgreeOff (removed (HexTurn.orient d l)) l r := by rw [orient_core]; exact a
  have atSite := (h.orient l).local_change geo s t g
  refine ⟨g.active,?_,?_,?_⟩
  · rintro w ⟨⟨i,m⟩,rfl|rfl⟩
    · exact (atSite i m).2.2.1
    exact (atSite i m).2.2.2.1
  · rintro ⟨i,m⟩
    exact ⟨(atSite i m).1,(atSite i m).2.1⟩
  rintro ⟨i,m⟩ j
  obtain ⟨_,_,_,_,ab,ac,ij,ik,ai⟩ := atSite i m
  have zero := faceZero_prefers (l := l) (d i) ai
  have a0 : l (HexTurn.orient d l i 2) = 0 := zero
  have one : l (HexTurn.orient d l i 5) = 1 :=
    common_bit ai (fun e => zero_ne_one (a0.symm.trans e))
  fin_cases j
  · exact ⟨zero,one⟩
  · exact ⟨ab.symm.trans zero,ij.symm.trans one⟩
  exact ⟨ac.symm.trans zero,ik.symm.trans one⟩

end
end FourColor.HexTurn
