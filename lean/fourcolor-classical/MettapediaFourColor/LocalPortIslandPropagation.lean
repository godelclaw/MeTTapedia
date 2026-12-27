import MettapediaFourColor.LocalPortIslandCorner

/-!
# Canonical marks forced by odd faces

At a vertex where the three faces are not all odd, the marking
is exact. Traverse opposite-face jumps only across edges with
both endpoints of this kind. Begin at odd faces having no
all-odd corner. Neither the seeds nor the paths use a colouring.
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

namespace Islands

open Junction.Opposite EndPiece

def safeJumps (D : Data G) : SimpleGraph (Face D) where
  Adj i j := i ≠ j ∧ ∃ l : G.Dart, ¬ ThreeOdd D l ∧ ¬ ThreeOdd D l.symm ∧
    tipAt D l = i ∧ tipAt D l.symm = j
  symm := by
    constructor
    rintro _ _ ⟨ne,l,p,q,rfl,rfl⟩
    exact ⟨ne.symm,l.symm,q,p,rfl,rfl⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Start (D : Data G) (x : Face D) :=
  OddFace D x ∧ ∀ l : G.Dart, left D l = x → ¬ ThreeOdd D l

def marks (D : Data G) (x : Face D) :=
  ∃ y, Start D y ∧ (safeJumps D).Reachable y x

include sphere g in
theorem seed (free : Independent D A) (single : SingleBlank D A) (h : Start D x) :
    A x := by
  by_contra off
  apply h.1
  refine ⟨_,(count_alternating (A := A) (D := D) (x := x) ?_).trans (two_mul _)⟩
  intro l e
  have t := usual sphere g free single (h.2 l e)
  unfold one uniqueOf tipAt at t
  rw [e] at t
  tauto

include sphere g in
theorem constant (free : Independent D A) (single : SingleBlank D A)
    (path : (safeJumps D).Reachable x y) : A x ↔ A y := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact Iff.rfl
  | tail _ e ih =>
    obtain ⟨_,l,p,q,rfl,rfl⟩ := e
    apply ih.trans
    have u := usual sphere g free single p
    have v : uniqueOf (A (outer D l)) (A (left D l)) (A (tipAt D l.symm)) :=
      usual sphere g free single q
    unfold one at u
    unfold uniqueOf at u v
    tauto

include sphere g in
theorem forced (free : Independent D A) (single : SingleBlank D A) (h : marks D x) : A x := by
  obtain ⟨i,u,v⟩ := h
  exact (constant sphere g free single v).mp (seed sphere g free single u)

include sphere g in
theorem collision (hit : ¬ Independent D (marks D)) (free : Independent D A) :
    ∃ i, ¬ A i ∧ 2 ≤ (blanks D A i).card := by
  by_contra no
  have single : SingleBlank D A :=
    fun i a => Nat.le_of_not_gt (fun many => no ⟨i,a,many⟩)
  exact hit (fun _ _ e a b => free e (forced sphere g free single a)
    (forced sphere g free single b))

end Islands


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
