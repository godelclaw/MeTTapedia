import MettapediaFourColor.StraightPoleSameWings
import MettapediaFourColor.LocalPortMultiArcLeft
import MettapediaFourColor.LocalPortMultiArcRight

/-!
# A seven-six edge with pentagons on both sides and one extra wing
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

/-- Two shared pentagons, with a further one extending the first
along the rim of a. -/
def Push (G : SimpleGraph W) [G.LocallyFinite] (a b : W) : Prop :=
  G.degree a = 7 ∧ G.degree b ≠ 5 ∧ G.Adj a b ∧
  ∃ x y t, G.Adj a x ∧ G.Adj b x ∧ G.Adj a y ∧ G.Adj b y ∧ x ≠ y ∧
    G.Adj a t ∧ G.Adj x t ∧ G.degree x = 5 ∧ G.degree y = 5 ∧ G.degree t = 5

def SideSix (geo : WheelGeometricDomain.Data R) :=
  ∃ (d : G.Dart) (num : G.degree d.fst = 0 + 5),
    ((∀ i : Index 0, held i = false → G.degree (places R d i) = leftHand.width i + 4) ∧
      G.degree (seam R geo d num (-2)) = 5) ∨
    ((∀ i : Index 0, held i = false → G.degree (places R d i) = rightHand.width i + 4) ∧
      G.degree (seam R geo d num (-1)) = 5)

include geo in
theorem push_six (hit : Push G a b) (db : G.degree b = 6) : SideSix geo := by
  obtain ⟨da,_,ab,x,y,t,ax,bx,ay,by',ne,at',xt,dx,dy,dt⟩ := hit
  obtain ⟨d,rfl,rfl⟩ := present_five geo ax.symm dx
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 0 + 5) dx bx.symm
  have num : G.degree d.fst = 0 + 5 := dx
  let P : Index 0 → W := places R d
  have adj (j : Index 0) : G.Adj d.fst (P j) := petal_adjacent R d _
  have con (j : Index 0) : G.Adj (P j) (P (j+1)) := places_adj geo d num j
  have inj : Function.Injective P := fun _ _ e =>
    neg_injective (petal_injective R d geo.cyclic num e)
  have nt : WheelNeighborhood.neighbor R d i ≠ t := fun e => by rw [← e,db] at dt; contradiction
  refine ⟨d,num,?_⟩
  rcases (petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial _ _).mp ab with h|h
  · have eq : i = 0 := by rw [h]; decide
    clear h
    subst i
    have r : P 2 = t := second_side geo (adj 1) (adj 0) (con 0).symm
      (adj 2) (con 1) xt at' (mt (@inj 0 2) (by decide)) nt
    have d2 : G.degree (P 2) = 5 := r.symm ▸ dt
    refine .inr ⟨?_,outside_five geo d num 1 by' ay ne dy⟩
    intro j hj
    fin_cases j <;> first | exact da | exact db | exact d2 | contradiction
  have eq : i = -(2 : Index 0) := add_right_cancel (b := 1) (h.symm.trans (by decide))
  subst i
  have l : P 0 = t := second_side geo (adj 1) (adj 2) (con 1)
    (adj 0) (con 0).symm xt at' (mt (@inj 2 0) (by decide)) nt
  have d0 : G.degree (P 0) = 5 := l.symm ▸ dt
  refine .inl ⟨?_,outside_five geo d num 2 ay by' ne dy⟩
  intro j hj
  fin_cases j <;> first | exact da | exact db | exact d0 | contradiction

end
end FourColor.Augment.Local.Straight.Surround
