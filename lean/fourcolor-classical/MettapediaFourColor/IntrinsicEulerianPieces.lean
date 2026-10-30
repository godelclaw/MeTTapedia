import MettapediaFourColor.IntrinsicCliqueAtoms
import MettapediaFourColor.EulerianSimpleColouring

/-!
# Intrinsically recognized assemblies of Eulerian pieces

The class is defined by its maximal induced pieces without a clique
separator of size at most three. Each such piece is either small or has
an actual even spherical triangular rotation. This is a geometric test,
not a supplied construction tree or a favourable-colouring hypothesis.

The generic separator theorem finds a strictly smaller split. A complete
colouring of each shore is reconstructed by one palette permutation.
No bounded size or width is imposed on an Eulerian piece.
-/

namespace FourColor.IntrinsicEulerianPieces

open Mettapedia.GraphTheory.FourColor
open CliqueSeparatorColouring IntrinsicCliqueAtoms

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- The actual induced graph, with its own spherical triangular rotation
and even ordinary vertex degrees. -/
def EvenSphere (s : Finset V) : Prop :=
  ∃ rotation : SimpleGraphDartRotation.Data (G.induce (s : Set V)),
    SphericalSixStarSupply.Sphere (G.induce (s : Set V)) rotation ∧
      ∀ v, Even ((G.induce (s : Set V)).degree v)

def Base (s : Finset V) : Prop := s.card ≤ 4 ∨ EvenSphere G s

def RecognizedPieces (s : Finset V) : Prop := Recognized G (Base G) s

theorem small_base (s : Finset V) (small : s.card ≤ 3) : Base G s :=
  Or.inl (small.trans (by decide))

theorem base_colourable {s : Finset V} (base : Base G s) :
    (G.induce (s : Set V)).Colorable 4 := by
  rcases base with small | ⟨rotation,sphere,even⟩
  · apply SimpleGraph.Colorable.mono (by simpa using small)
      (G.induce (s : Set V)).colorable_of_fintype
  · exact EulerianSimpleColouring.four_colourable _ rotation sphere even

/-- Non-base recognized graphs supply an actual proper separator; both
induced shores retain the same intrinsic class condition. -/
theorem base_or_split {s : Finset V} (recognized : RecognizedPieces G s) :
    Base G s ∨ ∃ left right, Split G s left right ∧
      RecognizedPieces G left ∧ RecognizedPieces G right := by
  by_cases atomic : IsAtom G s
  · apply Or.inl
    apply recognized s
    exact ⟨Finset.Subset.rfl,atomic,fun t st ts _ => Finset.Subset.antisymm ts st⟩
  · obtain ⟨left,right,split⟩ := not_not.mp atomic
    exact Or.inr ⟨left,right,split,
      recognized_shores G (Base G) (small_base G) split recognized⟩

/-- An unconditional colouring theorem for the intrinsically defined
class. No successful sequence or independent boundary choices are inputs. -/
theorem colourable_on {s : Finset V} (recognized : RecognizedPieces G s) :
    (G.induce (s : Set V)).Colorable 4 :=
  colorable_of_atoms G (fun t atom => base_colourable G (recognized t atom))

theorem four_colourable [Fintype V]
    (recognized : RecognizedPieces G Finset.univ) : G.Colorable 4 := by
  let C := (colourable_on G recognized).some
  exact ⟨SimpleGraph.Coloring.mk (fun v => C ⟨v,Finset.mem_univ v⟩)
    (fun adjacent => C.valid adjacent)⟩

end
end FourColor.IntrinsicEulerianPieces
