import MettapediaFourColor.StraightPoleRichIndex
import MettapediaFourColor.StraightPoleCrowdedWindow
import MettapediaFourColor.LocalPortTernaryPairedBend
import MettapediaFourColor.LocalPortTernaryMirroredBend
import MettapediaFourColor.LocalPortTernaryTripleBend
import MettapediaFourColor.LocalPortTernaryFarBend

/-!
# Private pentagons supply a moved seam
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

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

def Movable (geo : WheelGeometricDomain.Data R) : Prop :=
  ∃ (d : G.Dart) (hub : G.degree d.fst = 2+5),
    G.degree d.snd ≤ 6 ∧ ∃ (L : Layout 2 12), Row.Numbered L ∧
    (∀ i : Index 2, G.degree (places R d i) = L.width i + 4) ∧
    ∃ i, G.degree (seam R geo d hub (-i)) = 5 ∧ L.Via i

def private_row (j i : Index 2) : ℕ :=
  if i = 1 then 7 else if i.val < 3 ∨ i = j then 6 else 5

theorem choose_bend (j : Index 2) (hj : 3 ≤ j.val) :
    ∃ L : Layout 2 12, Row.Numbered L ∧
      (∀ i, private_row j i = L.width i + 4) ∧ L.Via 1 ∧ L.Via 2 := by
  fin_cases j <;> try contradiction
  · exact ⟨farBend,farBend_order,by decide +kernel,farBend_left,farBend_right⟩
  · exact ⟨mirrorBend,mirrorBend_order,by decide +kernel,mirrorBend_left,mirrorBend_right⟩
  · exact ⟨pairedBend,pairedBend_order,by decide +kernel,pairedBend_left,pairedBend_right⟩
  · exact ⟨tripleBend,tripleBend_order,by decide +kernel,tripleBend_left,tripleBend_right⟩

theorem rich_supplies (rich : RichPair G) : HasWindow R ∨ Movable geo := by
  obtain ⟨a,b,edge,da,db,both,low,first,last⟩ := rich
  obtain ⟨d,rfl,rfl⟩ := present_end geo edge da
  have hub : G.degree d.fst = 2+5 := da
  obtain ⟨j,row⟩ := private_index geo d hub low first
  by_cases hj : 3 ≤ j.val
  · right
    have read (i : Index 2) : G.degree (places R d i) = private_row j i := by
      unfold private_row
      split
      · subst i
        exact db
      next ne =>
        by_cases small : i.val < 3
        · rw [ite_eq_left (Or.inl small)]
          refine both _ (petal_adjacent R d _) ?_
          unfold places
          rw [petal_edge_iff R d geo.cyclic hub geo.triangular geo.triangle_facial]
          fin_cases i <;> first | contradiction | decide
        simpa only [small, false_or] using row i (by omega)
    have small : G.degree d.snd ≤ 6 := by
      have lim := read 0
      change G.degree ((R.vertexRotation ^ (0 : ℕ)) d).snd = private_row j 0 at lim
      rw [pow_zero] at lim
      exact le_of_eq lim
    obtain ⟨L,order,shape,left,right⟩ := choose_bend j hj
    refine ⟨d,hub,small,L,order,fun i => (read i).trans (shape i),?_⟩
    rcases rich_seam geo d hub last with h|h
    · exact ⟨1,h,left⟩
    · exact ⟨2,h,right⟩
  left
  refine four_window geo d hub 2 fun i lo hi => ?_
  have step : 3 ≤ (2+i).val := by fin_cases i <;> first | contradiction | decide
  exact (row (2+i) step).trans (ite_eq_right (by rintro rfl; contradiction))

end
end FourColor.Augment.Local.Straight.Surround
