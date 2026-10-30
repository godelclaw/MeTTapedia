import MettapediaFourColor.EulerianFourStarCycles
import MettapediaFourColor.EulerianFourStarConnectivity

/-!
# Spherical geometry and parity after a four-valent fold

The operation removes two vertex labels, six edges and four triangular
faces. The deleted darts have even multiplicity at each quotient vertex,
so the merged map is again Eulerian. All counts refer to actual carriers.
-/

namespace FourColor.EulerianFourStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open EulerianSphere EulerianDartGeometry
open scoped BigOperators

noncomputable section

def sourceIndex (p : Position) : Fin 4 :=
  if p.1 = 0 then 0 else if p.1 = 3 then p.2-1 else p.2

theorem erased_weight (w : Fin 4 → ℕ) (same : w 2 = w 0) :
    (∑ p ∈ erasedPositions, w (sourceIndex p)) = 8*w 0 + 2*w 1 + 2*w 3 := by
  have minus : (-1 : Fin 4) = 3 := rfl
  simp [erasedPositions,Finset.sum_filter,Fintype.sum_prod_type,Fin.sum_univ_succ,sourceIndex,minus]
  omega

attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 4 ≤ degree R v)

include geometry four minimum

theorem chart_projected_source (p : Position) :
    label R d (R.vertOf (chart R d p)) = label R d (neighbour R d (sourceIndex p)) := by
  obtain ⟨a,i⟩ := p
  fin_cases a
  · change label R d (R.vertOf (spoke R d i)) = label R d (neighbour R d 0)
    rw [spoke_source,label_hub,label_first]
  · rfl
  · exact congrArg (label R d) (R.vert_rho _)
  · exact congrArg (label R d) (back_source R d geometry four i)

theorem erased_degree (v : V) :
    ((removed R d).filter fun x => label R d (R.vertOf x) = v).card =
      8 * (if neighbour R d 0 = v then 1 else 0) +
      2 * (if label R d (neighbour R d 1) = v then 1 else 0) +
      2 * (if label R d (neighbour R d 3) = v then 1 else 0) := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,removed]
  rw [Finset.sum_image (fun a _ b _ h => chart_injective R d geometry four minimum h)]
  simp only [chart_projected_source R d geometry four minimum]
  have formula := erased_weight (fun i => if label R d (neighbour R d i) = v then 1 else 0)
    (by rw [label_third,label_first])
  simpa only [label_first] using formula

theorem erased_degree_even (v : V) :
    Even (((removed R d).filter fun x => label R d (R.vertOf x) = v).card) := by
  rw [erased_degree R d geometry four minimum]
  refine ⟨4 * (if neighbour R d 0 = v then 1 else 0) +
    (if label R d (neighbour R d 1) = v then 1 else 0) +
    (if label R d (neighbour R d 3) = v then 1 else 0),?_⟩
  omega

omit geometry four minimum in
theorem whole_fibre_even (even : EvenDegrees R) (v : V) :
    Even ((Finset.univ.filter fun x : R.D => label R d (R.vertOf x) = v).card) := by
  let vertices := Finset.univ.filter fun u : V => label R d u = v
  let darts := Finset.univ.filter fun x : R.D => label R d (R.vertOf x) = v
  have partition : darts.card = ∑ u ∈ vertices, (darts.filter fun x => R.vertOf x = u).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩)
  have fibres (u : V) (hu : u ∈ vertices) : (darts.filter fun x => R.vertOf x = u) = R.dartsAt u := by
    have label_u := (Finset.mem_filter.mp hu).2
    ext x
    simp only [darts,RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h.2,fun h => ⟨h ▸ label_u,h⟩⟩
  have count : darts.card = ∑ u ∈ vertices, degree R u := by
    rw [partition]
    exact Finset.sum_congr rfl (fun u hu => congrArg Finset.card (fibres u hu))
  change Even darts.card
  rw [count]
  have all (s : Finset V) : Even (∑ u ∈ s, degree R u) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact (even a).add ih
  exact all vertices

theorem folded_degree (legal : LegalPair R d) (v : FoldVertex R d) :
    degree (reduced R d geometry four minimum legal) v =
      (Finset.univ.filter fun x : R.D => keep R d x ∧ label R d (R.vertOf x) = v.val).card := by
  unfold degree RotationSystem.dartsAt
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property,
      congrArg Subtype.val (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ same
    exact Subtype.ext same
  · intro x hx
    obtain ⟨_,hk,hv⟩ := Finset.mem_filter.mp hx
    exact ⟨⟨x,hk⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext hv⟩,rfl⟩

theorem folded_degree_balance (legal : LegalPair R d) (v : FoldVertex R d) :
    degree (reduced R d geometry four minimum legal) v +
      ((removed R d).filter fun x => label R d (R.vertOf x) = v.val).card =
      (Finset.univ.filter fun x : R.D => label R d (R.vertOf x) = v.val).card := by
  rw [folded_degree]
  let fibre := Finset.univ.filter fun x : R.D => label R d (R.vertOf x) = v.val
  have balance := Finset.card_filter_add_card_filter_not (s := fibre) (keep R d)
  have kept : fibre.filter (keep R d) =
      Finset.univ.filter (fun x : R.D => keep R d x ∧ label R d (R.vertOf x) = v.val) := by
    ext x
    simp [fibre,and_comm]
  have erased : fibre.filter (fun x => ¬ keep R d x) =
      (removed R d).filter (fun x => label R d (R.vertOf x) = v.val) := by
    ext x
    simp [fibre,keep,and_comm]
  rw [kept,erased] at balance
  exact balance

theorem even_reduced (legal : LegalPair R d) (even : EvenDegrees R) :
    EvenDegrees (reduced R d geometry four minimum legal) := by
  intro v
  have balance := folded_degree_balance R d geometry four minimum legal v
  have total := whole_fibre_even R d even v.val
  rw [← balance,Nat.even_add] at total
  exact total.mpr (erased_degree_even R d geometry four minimum v.val)

theorem triangles_reduced (legal : LegalPair R d) :
    ∀ f : OrbitFace (reduced R d geometry four minimum legal),
      (orbitFaceDarts (reduced R d geometry four minimum legal) f).card = 3 :=
  triangles_of_cube _ (reduced_face_cube R d geometry four minimum legal)

/-- The actual folded rotation is again a connected spherical triangulation. -/
theorem sphere_reduced (legal : LegalPair R d) :
    Geometry (reduced R d geometry four minimum legal) := by
  let S := reduced R d geometry four minimum legal
  have vertices := folded_vertex_count R d
  have darts := reduced_dart_count R d geometry four minimum legal
  have old := EulerianSphere.curvature R geometry
  have degrees : (∑ v : V, (degree R v : ℤ)) = Fintype.card R.D := by
    exact_mod_cast sum_degrees R
  rw [Finset.sum_sub_distrib,degrees] at old
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at old
  have faces : Fintype.card S.D = 3 * Fintype.card (OrbitFace S) := by
    calc
      _ = ∑ f : OrbitFace S, (orbitFaceDarts S f).card :=
        (sum_card_orbitFaceDarts_eq_card_darts S).symm
      _ = ∑ _f : OrbitFace S, 3 :=
        Finset.sum_congr rfl (fun f _ => triangles_reduced R d geometry four minimum legal f)
      _ = _ := by simp [Nat.mul_comm]
  have edges := S.card_darts_eq_twice_card_edges
  refine ⟨connected_reduced R d geometry four minimum legal,
    cyclic_reduced R d geometry four minimum legal,?_,triangles_reduced R d geometry four minimum legal⟩
  dsimp [S] at faces edges
  omega

end
end FourColor.EulerianFourStar
