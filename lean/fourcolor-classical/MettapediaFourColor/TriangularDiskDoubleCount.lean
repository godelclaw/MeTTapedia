import MettapediaFourColor.TriangularDiskDoubleFaces

/-!
# Euler counts for the actual disk double

The simple outer facial walk identifies each boundary vertex once.
Only these vertices are shared between sheets. All inner face darts are
duplicated, while the new edge names are computed from their involution.
The original disk Euler equation therefore supplies the double's Euler
equation without a planarity assumption on the constructed output.
-/
namespace FourColor.TriangularDiskDouble
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

abbrev OuterDart := {d : R.D // dartOrbitFace R d = outer R}

def boundaryReading : OuterDart R → {v : V // boundary R v} :=
  fun d => ⟨R.vertOf d.val,⟨d.val,d.property,rfl⟩⟩

theorem boundary_reading_surjective : Function.Surjective (boundaryReading R) := by
  intro v
  obtain ⟨d,face,source⟩ := v.property
  exact ⟨⟨d,face⟩,Subtype.ext source⟩

theorem outer_dart_count : Fintype.card (OuterDart R) = (orbitFaceDarts R (outer R)).card := by
  rw [Fintype.card_subtype]
  rfl

theorem boundary_count
    (simple : Function.Injective (fun d : OuterDart R => R.vertOf d.val)) :
    Fintype.card {v : V // boundary R v} = (orbitFaceDarts R (outer R)).card := by
  have bijective : Function.Bijective (boundaryReading R) :=
    ⟨fun d e same => simple (congrArg (fun v => v.val) same),boundary_reading_surjective R⟩
  exact (Fintype.card_of_bijective bijective).symm.trans (outer_dart_count R)

theorem vertex_count : Fintype.card (Vertex R) + Fintype.card {v : V // boundary R v} =
    2 * Fintype.card V := by
  have count := Fintype.card_subtype_compl (boundary R)
  have bound := Fintype.card_subtype_le (boundary R)
  simp only [Vertex,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

theorem inner_outer_count : Fintype.card (Inner R) + Fintype.card (OuterDart R) =
    Fintype.card R.D := by
  have count := Fintype.card_subtype_compl (fun d : R.D => dartOrbitFace R d = outer R)
  have bound := Fintype.card_subtype_le (fun d : R.D => dartOrbitFace R d = outer R)
  change Fintype.card (Inner R) = Fintype.card R.D - Fintype.card (OuterDart R) at count
  change Fintype.card (OuterDart R) ≤ Fintype.card R.D at bound
  omega

theorem dart_count : Fintype.card (Dart R) + 2 * (orbitFaceDarts R (outer R)).card =
    2 * Fintype.card R.D := by
  have count := inner_outer_count R
  rw [outer_dart_count] at count
  simp only [Dart,Fintype.card_prod,Fintype.card_bool]
  omega

theorem original_face_balance
    (triangles : ∀ f : OrbitFace R, f ≠ outer R → (orbitFaceDarts R f).card = 3) :
    3 * Fintype.card (OrbitFace R) + (orbitFaceDarts R (outer R)).card =
      Fintype.card R.D + 3 := by
  have count := sum_card_orbitFaceDarts_eq_card_darts R
  have split := Finset.sum_erase_add (Finset.univ : Finset (OrbitFace R))
    (fun f => (orbitFaceDarts R f).card) (Finset.mem_univ (outer R))
  have inner : (∑ f ∈ (Finset.univ : Finset (OrbitFace R)).erase (outer R),
      (orbitFaceDarts R f).card) =
      3 * ((Finset.univ : Finset (OrbitFace R)).erase (outer R)).card := by
    calc
      _ = ∑ _f ∈ (Finset.univ : Finset (OrbitFace R)).erase (outer R), 3 := by
        apply Finset.sum_congr rfl
        intro f member
        exact triangles f (Finset.mem_erase.mp member).1
      _ = _ := by simp [Nat.mul_comm]
  have erase := Finset.card_erase_add_one (s := (Finset.univ : Finset (OrbitFace R)))
    (Finset.mem_univ (outer R))
  rw [count,inner] at split
  simp only [Finset.card_univ] at erase
  omega

theorem double_face_count (root : Inner R)
    (triangles : ∀ f : OrbitFace R, f ≠ outer R → (orbitFaceDarts R f).card = 3) :
    Fintype.card (Dart R) = 3 * Fintype.card (OrbitFace (system R root)) := by
  calc
    _ = ∑ f : OrbitFace (system R root), (orbitFaceDarts (system R root) f).card :=
      (sum_card_orbitFaceDarts_eq_card_darts _).symm
    _ = ∑ _f : OrbitFace (system R root), 3 :=
      Finset.sum_congr rfl (fun f _ => native_triangles R root triangles f)
    _ = _ := by simp [Nat.mul_comm]

theorem euler (root : Inner R)
    (simple : Function.Injective (fun d : OuterDart R => R.vertOf d.val))
    (triangles : ∀ f : OrbitFace R, f ≠ outer R → (orbitFaceDarts R f).card = 3)
    (original : (Fintype.card V : ℤ) - Fintype.card E + Fintype.card (OrbitFace R) = 2) :
    (Fintype.card (Vertex R) : ℤ) - Fintype.card (raw R root).Edge +
      Fintype.card (OrbitFace (system R root)) = 2 := by
  have vertices := vertex_count R
  rw [boundary_count R simple] at vertices
  have darts := dart_count R
  have originalFaces := original_face_balance R triangles
  have newFaces := double_face_count R root triangles
  have oldEdges := R.card_darts_eq_twice_card_edges
  have newEdges := (system R root).card_darts_eq_twice_card_edges
  change Fintype.card (Dart R) = 2 * Fintype.card (raw R root).Edge at newEdges
  omega

end
end FourColor.TriangularDiskDouble
