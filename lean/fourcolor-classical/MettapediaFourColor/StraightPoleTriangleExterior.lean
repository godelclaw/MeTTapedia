import MettapediaFourColor.LocalPortThreeFivesHole
import MettapediaFourColor.StraightPoleTriangleSupply

/-!
# The three centres stay outside the comparison of the two colourings
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] [DecidableEq W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable


open Port.Wheel Parallel Ternary

open Port Port.Dual Fin.NatCast
open Port.Wheel.Parallel.Ternary.ThreeFives

variable (d : G.Dart)
local notation "H" => MultiArc.graph keep R d

def triple (R : Data G) (d : G.Dart) : Finset W :=
  {d.fst,places R d (1 : Index 0),places R d (2 : Index 0)}

omit [G.LocallyFinite] [Fintype W] in
theorem triple_hidden (v : W) : v ∈ triple R d ↔ MultiArc.hidden keep R d v := by
  simp only [triple,Finset.mem_insert,Finset.mem_singleton,MultiArc.hidden]
  apply or_congr_right
  constructor
  · rintro (e|e)
    · exact ⟨1,rfl,e⟩
    · exact ⟨2,rfl,e⟩
  rintro ⟨i,u,rfl⟩
  fin_cases i <;> first | left; rfl | right; rfl | exact False.elim (Bool.noConfusion u)

omit [Fintype W] in
include geo in
theorem triple_size [Finite W] (h : TriangleAt R d) : (triple R d).card = 3 := by
  let _ := Fintype.ofFinite W
  have nh (i : Index 0) : d.fst ≠ places R d i := (petal_adjacent R d (-i)).ne
  have nz : places R d (1 : Index 0) ≠ places R d (2 : Index 0) :=
    (places_adj geo d (show G.degree d.fst = 0+5 from h.1) 1).ne
  simp [triple,nh,nz]

include geo in
theorem outside_sparse (h : TriangleAt R d)
    (total : (∑ x, G.degree x) + 12 = 6 * Fintype.card W) :
    (ThreeFives.arcs H (triple R d)ᶜ).card + 12 < 6 * (triple R d)ᶜ.card := by
  have sub : ThreeFives.arcs H (triple R d)ᶜ ⊆ ThreeFives.arcs G (triple R d)ᶜ := by
    intro e m
    obtain ⟨u,v,t⟩ := ThreeFives.mem_arcs.mp m
    exact ThreeFives.mem_arcs.mpr ⟨u,v,t.2.2⟩
  refine lt_of_le_of_lt (Nat.add_le_add_right (Finset.card_le_card sub) 12)
    (sparse_hole G total _ (triple_size geo d h) ?_)
  intro x m
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end
end FourColor.Augment.Local.Straight.Surround
