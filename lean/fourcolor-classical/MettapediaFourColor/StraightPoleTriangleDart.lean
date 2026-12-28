import MettapediaFourColor.LocalPortThreeFivesNetwork
import MettapediaFourColor.StraightPoleLeafDeficit
import MettapediaFourColor.StraightPoleHotFit

/-!
# Read a triangle of pentagons directly in the rotation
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


open Port.Wheel Parallel Ternary

open Port Port.Dual Fin.NatCast
open Port.Wheel.Parallel.Ternary.ThreeFives

abbrev TriangleAt (R : Data G) (d : G.Dart) :=
  G.degree d.fst = 5 ∧ G.degree (places R d (1 : Index 0)) = 5 ∧
    G.degree (places R d (2 : Index 0)) = 5

include geo in
theorem triangle_dart (dp : G.degree p = 5) (px : G.Adj p x) (py : G.Adj p y)
    (xy : G.Adj x y) (dx : G.degree x = 5) (dy : G.degree y = 5) :
    ∃ d : G.Dart, d.fst = p ∧ TriangleAt R d ∧
      ((places R d (1 : Index 0) = x ∧ places R d (2 : Index 0) = y) ∨
       (places R d (1 : Index 0) = y ∧ places R d (2 : Index 0) = x)) := by
  let _ := Fintype.ofFinite W
  let d : G.Dart := ⟨(p,x),px⟩
  let l : Index 0 → W := places R d
  have num : G.degree d.fst = 0 + 5 := dp
  have pick : y = l 4 ∨ y = l 1 :=
    EndCount.two_facets geo px (petal_adjacent R d _) (places_adj geo d num 4).symm
      (petal_adjacent R d _) (places_adj geo d num 0) (places_ne geo d num 4) py xy
  have pair : ∃ j : Index 0, l (j+1) = x ∧ l (j+2) = y ∨
      l (j+1) = y ∧ l (j+2) = x := by
    rcases pick with h|h
    · exact ⟨3,.inr ⟨h.symm,rfl⟩⟩
    exact ⟨4,.inl ⟨rfl,h.symm⟩⟩
  obtain ⟨j,h⟩ := pair
  let b := WheelNeighborhood.around R d (-j).val
  have hp : b.fst = p := WheelNeighborhood.around_fst R d _
  have shift (i : Index 0) : places R b i = l (j+i) := by
    dsimp only [places,l,b]
    rw [petal_turn geo d num (-j) (-i),show -j + -i = -(j+i) by abel]
  refine ⟨b,hp,?_⟩
  rw [TriangleAt,shift 1,shift 2,hp]
  refine ⟨⟨dp,?_⟩,h⟩
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> exact ⟨by assumption,by assumption⟩

omit [Finite W] in
theorem hidden_degrees {d : G.Dart} (h : TriangleAt R d) (i : Index 0)
    (k : keep i = false) : G.degree (petal R d (-i)) = ThreeFives.shell.width i + 4 := by
  fin_cases i <;> first | exact h.2.1 | exact h.2.2 | exact False.elim (Bool.noConfusion k)

end
end FourColor.Augment.Local.Straight.Surround
