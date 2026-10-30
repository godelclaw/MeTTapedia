import MettapediaFourColor.EulerianTwoStarVertices
import MettapediaFourColor.EulerianStarColouring

/-!
# Closed degree-two reduction of an Eulerian spherical triangulation

The native deletion loses one vertex and six darts. Its cyclic geometry,
triangular faces and connectivity are computed in the preceding modules.
Each surviving neighbour loses two dart occurrences, so even degrees are
preserved. Euler balance then supplies the smaller spherical map.
-/

namespace FourColor.EulerianTwoStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianDartGeometry
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (two : degree R (R.vertOf d) = 2) (nonbase : 3 < Fintype.card V)

include geometry two nonbase

theorem dart_count_reduced : Fintype.card (reduced R d geometry two nonbase).D + 6 =
    Fintype.card R.D := by
  have card : Fintype.card (reduced R d geometry two nonbase).D = (removed R d)ᶜ.card := by
    change Fintype.card {x : R.D // keep R d x} = _
    exact Fintype.card_of_subtype (removed R d)ᶜ (fun x => by simp [keep])
  have total := Finset.card_compl_add_card (removed R d)
  rw [← card,removed_card R d geometry two] at total
  exact total

omit nonbase in
theorem removed_degree_even (v : V) (away : v ≠ R.vertOf d) :
    Even (((removed R d).filter fun x => R.vertOf x = v).card) := by
  have va := R.no_self_loops d
  have vb : R.vertOf d ≠ R.vertOf (R.alpha (R.rho d)) := by
    simpa only [R.vert_rho] using R.no_self_loops (R.rho d)
  have ab := two_rim_distinct_vertices R geometry d two
  have target := outer_edge_target R d geometry two
  have first_distinct : R.alpha d ≠ R.rho (R.alpha d) := by
    intro same
    have e := congrArg (fun x => R.vertOf (R.alpha x)) same
    rw [R.alpha_involutive,target] at e
    exact vb e
  have second_distinct : R.alpha (R.rho d) ≠ R.alpha (R.rho (R.alpha d)) := by
    intro same
    have e := congrArg R.vertOf (R.alpha.injective same)
    rw [R.vert_rho,R.vert_rho] at e
    exact va e
  by_cases first : R.vertOf (R.alpha d) = v
  · subst v
    simp [removed,Finset.filter_insert,Finset.filter_singleton,R.vert_rho,target,va,va.symm,ab,ab.symm,first_distinct]
  · by_cases second : R.vertOf (R.alpha (R.rho d)) = v
    · subst v
      simp [removed,Finset.filter_insert,Finset.filter_singleton,R.vert_rho,target,vb,vb.symm,ab,ab.symm,second_distinct]
    · simp [removed,Finset.filter_insert,Finset.filter_singleton,R.vert_rho,target,away,away.symm,first,second]

theorem degree_balance (v : EulerianDartDeletion.Vertex R (keep R d)) :
    degree (reduced R d geometry two nonbase) v +
      ((removed R d).filter fun x => R.vertOf x = v.val).card = degree R v.val := by
  rw [reduced,EulerianDartDeletion.degree_eq]
  have split := Finset.card_filter_add_card_filter_not
    (s := R.dartsAt v.val) (keep R d)
  have kept : (R.dartsAt v.val).filter (keep R d) =
      Finset.univ.filter (fun x : R.D => keep R d x ∧ R.vertOf x = v.val) := by
    ext x
    simp [RotationSystem.dartsAt,and_comm]
  have erased : (R.dartsAt v.val).filter (fun x => ¬ keep R d x) =
      (removed R d).filter (fun x => R.vertOf x = v.val) := by
    ext x
    simp [RotationSystem.dartsAt,keep,and_comm]
  rw [kept,erased] at split
  exact split

theorem even_reduced (even : EvenDegrees R) : EvenDegrees (reduced R d geometry two nonbase) := by
  intro v
  have balance := degree_balance R d geometry two nonbase v
  have sum_even := even v.val
  rw [← balance,Nat.even_add] at sum_even
  exact sum_even.mpr (removed_degree_even R d geometry two v.val
    ((retained_vertex_iff R d geometry two nonbase v.val).mp v.property))

theorem sphere_reduced : Geometry (reduced R d geometry two nonbase) := by
  let S := reduced R d geometry two nonbase
  have vertices := vertex_count R d geometry two nonbase
  have darts := dart_count_reduced R d geometry two nonbase
  have old := EulerianSphere.curvature R geometry
  have degrees : (∑ v : V, (degree R v : ℤ)) = Fintype.card R.D := by
    exact_mod_cast sum_degrees R
  rw [Finset.sum_sub_distrib,degrees] at old
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at old
  have face_count : Fintype.card S.D = 3 * Fintype.card (OrbitFace S) := by
    calc
      _ = ∑ f : OrbitFace S, (orbitFaceDarts S f).card :=
        (sum_card_orbitFaceDarts_eq_card_darts S).symm
      _ = ∑ _f : OrbitFace S, 3 :=
        Finset.sum_congr rfl (fun f _ => triangles_reduced R d geometry two nonbase f)
      _ = _ := by simp [Nat.mul_comm]
  have edge_count := S.card_darts_eq_twice_card_edges
  refine ⟨connected_reduced R d geometry two nonbase,
    EulerianDartDeletion.cyclic R (keep R d) (keep_closed R d) geometry
      (outer R d geometry two nonbase),?_,triangles_reduced R d geometry two nonbase⟩
  dsimp [S] at face_count edge_count
  omega

def pullColour
    (C : (rotationPrimalGraph (reduced R d geometry two nonbase)).Coloring (Fin 3))
    (v : V) : Fin 3 :=
  if h : v = R.vertOf d then 0
  else C ⟨v,(retained_vertex_iff R d geometry two nonbase v).mpr h⟩

/-- Every complete smaller colouring reconstructs the original graph and
keeps the colour of every surviving vertex literally unchanged. -/
theorem reconstruct
    (C : (rotationPrimalGraph (reduced R d geometry two nonbase)).Coloring (Fin 3)) :
    ∃ D : (rotationPrimalGraph R).Coloring (Fin 3),
      ∀ v : EulerianDartDeletion.Vertex R (keep R d), D v.val = C v := by
  let c := pullColour R d geometry two nonbase C
  have proper : EulerianStarColouring.ProperAway (G := rotationPrimalGraph R) (R.vertOf d) c := by
    intro u v hu hv edge
    change pullColour R d geometry two nonbase C u ≠ pullColour R d geometry two nonbase C v
    simp only [pullColour,dite_eq_right hu,dite_eq_right hv]
    exact C.valid ((induced_adjacency R d geometry two nonbase _ _).mpr edge)
  have neighbors : ∀ v, (rotationPrimalGraph R).Adj (R.vertOf d) v →
      v = R.vertOf (R.alpha d) ∨ v = R.vertOf (R.alpha (R.rho d)) := by
    rintro v ⟨x,src,dst⟩
    have member : x ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt,src]
    rw [two_star R geometry d two] at member
    rcases Finset.mem_insert.mp member with eq | member
    · exact Or.inl (dst.symm.trans (congrArg (fun x => R.vertOf (R.alpha x)) eq))
    · exact Or.inr (dst.symm.trans
        (congrArg (fun x => R.vertOf (R.alpha x)) (Finset.mem_singleton.mp member)))
  obtain ⟨D,agrees⟩ := EulerianStarColouring.restore_two
    (R.vertOf d) (R.vertOf (R.alpha d)) (R.vertOf (R.alpha (R.rho d))) c proper neighbors
  refine ⟨D,fun v => ?_⟩
  have away := (retained_vertex_iff R d geometry two nonbase v.val).mp v.property
  rw [agrees _ away]
  change pullColour R d geometry two nonbase C v.val = C v
  simp only [pullColour,dite_eq_right away]

/-- One genuine supplied reduction: native class preservation, actual dart
descent, and compatible reconstruction from every whole smaller colouring. -/
theorem degree_two_reduction (even : EvenDegrees R) :
    Geometry (reduced R d geometry two nonbase) ∧
    EvenDegrees (reduced R d geometry two nonbase) ∧
    Fintype.card (reduced R d geometry two nonbase).D + 6 = Fintype.card R.D ∧
    (∀ C : (rotationPrimalGraph (reduced R d geometry two nonbase)).Coloring (Fin 3),
      ∃ D : (rotationPrimalGraph R).Coloring (Fin 3),
        ∀ v : EulerianDartDeletion.Vertex R (keep R d), D v.val = C v) :=
  ⟨sphere_reduced R d geometry two nonbase,even_reduced R d geometry two nonbase even,
    dart_count_reduced R d geometry two nonbase,reconstruct R d geometry two nonbase⟩

end
end FourColor.EulerianTwoStar
