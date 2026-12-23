import MettapediaFourColor.LocalPortLayout

/-!
# Choosing compatible seams and reading the resulting colours

The geometric condition is that a degree-five petal never has
both its flanking seams selected. An edge between two selected
seams would supply just such a petal by the five-cycle filling law.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k]

namespace Layout
open GeometricWheelIndependentHats (seam)
variable (L : Layout n k)
variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

theorem seam_eq (i : Index n) :
    L.z geo d degree profile ord (L.start i) = seam R geo d degree (-i) := by
  have t := L.read_end geo d degree profile ord (i-1)
  unfold point at t
  rw [sub_add_cancel,show -(i-1) = -i+1 from by abel] at t
  exact t

theorem outermost (j : Fin k) :
    L.z geo d degree profile ord j ∉ core G d.fst ∧
    ∃ w, G.Adj d.fst w ∧ G.Adj w (L.z geo d degree profile ord j) := by
  let a := L.port d profile ((Equiv.ofBijective L.place ord.exact_order).symm j)
  exact ⟨not_or.mpr ⟨boundary_ne_hub R d geo.cyclic degree geo.triangular a,
    hub_not_adj_boundary R d geo.cyclic degree geo.triangular geo.triangle_facial a⟩,
    petal R d a.1,petal_adjacent R d _,boundary_adjacent R d geo.cyclic degree geo.triangular a⟩

def selected (T : Set (Index n)) :=
  {v | ∃ i ∈ T, L.z geo d degree profile ord (L.start i) = v}

variable {T : Set (Index n)}

theorem layer (allow : L.Allowed T) :
    Layer G d.fst (L.selected geo d degree profile ord T) := by
  constructor
  · rintro _ ⟨i,_,rfl⟩
    exact (L.outermost geo d degree profile ord _).1
  · rintro _ ⟨i,_,rfl⟩
    exact (L.outermost geo d degree profile ord _).2
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ e
  have diff : i ≠ j := by
    rintro rfl
    exact e.ne rfl
  rw [seam_eq,seam_eq] at e
  obtain ⟨a,low,ei,ej⟩ := GeometricWheelIndependentHats.adjacent_seams R geo d degree _ _ e
  have bad : L.width (-a) = 1 := by
    have h := profile (-a)
    rw [neg_neg,low] at h
    omega
  have sides (l) (h : G.Adj (petal R d a) (seam R geo d degree (-l))) :
      l = -a ∨ l = -a + 1 := by
    rcases (GeometricWheelIndependentHats.petal_seam_iff R geo d degree _ _).mp h with h|h
    · left; rw [h,neg_neg]
    right; rw [h]; abel
  rcases sides i ei with rfl|rfl <;> rcases sides j ej with rfl|rfl
  · exact diff rfl
  · exact allow _ hi hj bad
  · exact allow _ hj hi bad
  exact diff rfl

theorem furnish (allow : L.Allowed T) (supply : Supply G d.fst) :
    ∃ p a, Paint G d.fst (L.selected geo d degree profile ord T) p a ∧
      L.Entry T (p ∘ L.z geo d degree profile ord) a := by
  obtain ⟨p,a,h⟩ := supply.paint (L.layer geo d degree profile ord allow)
  refine ⟨p,a,h,fun j => ⟨fun eq => ?_,?_⟩⟩
  · have g := L.outermost geo d degree profile ord j
    by_contra no
    refine h.other _ ?_ g.1 g.2 eq
    rintro ⟨i,hi,e⟩
    exact no ⟨i,hi,L.separate geo d degree profile ord e⟩
  rintro ⟨i,t,rfl⟩
  exact h.chosen _ ⟨i,t,rfl⟩

end Layout
end
end FourColor.Augment.Local.Port.Wheel
