import MettapediaFourColor.LocalPortThreeFivesClass

/-!
# An exterior window of three whole-component changes
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


def Few (H : SimpleGraph W) (p q : W → Ink) :=
  Vertex.Step H p q ∨ ∃ u, Vertex.Step H p u ∧
    (Vertex.Step H u q ∨ ∃ v, Vertex.Step H u v ∧ Vertex.Step H v q)

theorem Few.route (s : Few H p q) : Vertex.Route H p q := by
  rcases s with h|⟨u,h,i|⟨v,i,j⟩⟩
  · exact .single h
  · exact (Relation.ReflTransGen.single h).tail i
  exact ((Relation.ReflTransGen.single h).tail i).tail j

abbrev available (c x y z : Ink) := c ≠ x ∧ c ≠ y ∧ c ≠ z

abbrev Direct (w : Word 6) := ∃ x y z : Ink, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
  available x (w 0) (w 1) (w 2) ∧ available y (w 2) (w 3) (w 4) ∧
  available z (w 4) (w 5) (w 0)

theorem direct {w : Word 6} (ok : Proper w) (win : Direct w) : Fills w := by
  obtain ⟨x,y,z,xy,yz,zx,⟨x0,x1,x2⟩,⟨y2,y3,y4⟩,⟨z4,z5,z0⟩⟩ := win
  refine ⟨z,![w 0,x,y,w 4,w 5],?_⟩
  intro i
  fin_cases i
  · exact ⟨z0.symm,x0.symm,fun _ => rfl,fun no => False.elim (Bool.noConfusion no)⟩
  · refine ⟨zx.symm,xy,fun no => False.elim (Bool.noConfusion no),fun _ t => ?_⟩
    fin_cases t
    · exact x1
    · exact x2
  · refine ⟨yz,y4,fun no => False.elim (Bool.noConfusion no),fun _ t => ?_⟩
    fin_cases t
    · exact y2
    · exact y3
  · exact ⟨z4.symm,ok 4,fun _ => rfl,fun no => False.elim (Bool.noConfusion no)⟩
  · exact ⟨z5.symm,ok 5,fun _ => rfl,fun no => False.elim (Bool.noConfusion no)⟩

abbrev NoExit (w : Word 6) := Request w ∨ ¬ Direct w

def picture (x y z a b c : Ink) : Word 6 := ![x,a,y,b,z,c]

theorem picture_read (w : Word 6) :
    picture (w 0) (w 2) (w 4) (w 1) (w 3) (w 5) = w := by
  funext i
  fin_cases i <;> rfl

theorem uniform_mids {w : Word 6} (easy : NoExit w)
    (e : w 0 = 0) (f : w 2 = 0) (g : w 4 = 0)
    (m1 : w 1 ≠ 0) (m3 : w 3 ≠ 0) (m5 : w 5 ≠ 0) :
    w 1 = w 3 ∧ w 3 = w 5 := by
  have check : ∀ a b c : Ink, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      NoExit (picture 0 0 0 a b c) → a = b ∧ b = c := by
    decide +kernel
  apply check _ _ _ m1 m3 m5
  have read := picture_read w
  rw [e,f,g] at read
  rwa [read]

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
