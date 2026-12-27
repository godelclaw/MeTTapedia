import MettapediaFourColor.LocalPortOppositeSeed

/-!
# An exact recognition test

Connect two faces if they occur as the opposite tips of a
single edge. A pair of adjacent faces in different components
finds a cover. Conversely every cover produces such a pair
on the boundary of each selected face.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

namespace Opposite

def jumps (D : Data G) : SimpleGraph (Face D) where
  Adj x y := x ≠ y ∧ ∃ l : G.Dart, tipAt D l = x ∧ tipAt D l.symm = y
  symm := by
    constructor
    rintro _ _ ⟨ne,l,rfl,rfl⟩
    exact ⟨ne.symm,l.symm,rfl,rfl⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem jump (l : G.Dart) :
    (jumps D).Reachable (tipAt D l) (tipAt D l.symm) := by
  by_cases e : tipAt D l = tipAt D l.symm
  · rw [e]
  exact Adj.reachable ⟨e,l,rfl,rfl⟩

theorem coherent_component (x : Face D) : Coherent D ((jumps D).Reachable x) := by
  intro l
  exact ⟨fun w => w.trans (jump l),fun w => w.trans (jump l).symm⟩

theorem coherent_cover (t : Cover D A) : Coherent D A := by
  intro l
  have a := t l
  have b : uniqueOf (A (outer D l)) (A (left D l)) (A (tipAt D l.symm)) := t l.symm
  unfold one uniqueOf at a
  unfold uniqueOf at b
  tauto

theorem follows (t : Cover D A) (path : (jumps D).Reachable x y) : A x ↔ A y := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact Iff.rfl
  | tail _ e ih =>
    obtain ⟨_,l,rfl,rfl⟩ := e
    exact ih.trans (coherent_cover t l)

theorem split_link (t : Cover D A) (w : A (left D m)) :
    ¬ (jumps D).Reachable (left D m) (outer D m) := by
  intro path
  have z := (follows t path).mp w
  have b := t m
  unfold one uniqueOf at b
  tauto

include sphere g in
theorem from_jump (e : ¬ (jumps D).Reachable (left D m) (outer D m)) :
    ∃ A, Cover D A := by
  let A := (jumps D).Reachable (left D m)
  have c : Coherent D A := coherent_component _
  have f : A (left D m) := .refl _
  have h : ¬ A (outer D m) := e
  by_cases k : A (tipAt D m)
  · let S := fun u => ¬ A u
    have d : Coherent D S := fun l => not_congr (c l)
    exact ⟨S,propagate sphere g d (m := m) (.inr (.inl ⟨not_not.mpr f,h,not_not.mpr k⟩))⟩
  exact ⟨A,propagate sphere g c (m := m) (.inl ⟨f,h,k⟩)⟩

include sphere g in
theorem recognize (l : G.Dart) :
    (∃ A, Cover D A) ↔ ∃ m : G.Dart, ¬ (jumps D).Reachable (left D m) (outer D m) := by
  constructor
  · rintro ⟨A,t⟩
    rcases t l with h|h|h
    · exact ⟨l,split_link t h.1⟩
    · exact ⟨l.symm,split_link t h.2.1⟩
    exact ⟨(advance D l).symm,split_link t h.2.2⟩
  rintro ⟨m,e⟩
  exact from_jump sphere g e

end Opposite


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
