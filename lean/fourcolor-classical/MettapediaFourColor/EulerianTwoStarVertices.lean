import MettapediaFourColor.EulerianTwoStarFaces

/-!
# Surviving vertices and edges of degree-two deletion

The deleted hub is the only lost vertex. All adjacency between the other
vertices survives, because the second rim edge replaces the deleted one.
The labels therefore identify the reduced primal graph with the graph
induced away from the hub, while its rotation retains parallel edges.
-/

namespace FourColor.EulerianTwoStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (two : degree R (R.vertOf d) = 2) (nonbase : 3 < Fintype.card V)

include geometry two nonbase

omit nonbase in
theorem retained_rim_source :
    R.vertOf (R.alpha (R.rho (R.alpha (R.rho d)))) = R.vertOf (R.alpha d) := by
  rw [← R.vert_rho (R.alpha (R.rho (R.alpha (R.rho d)))),
    (two_triangle_links R geometry d two).2]

/-- The existential here concerns a surviving dart, not a colouring. -/
theorem retained_vertex_iff (v : V) :
    (∃ x : R.D, keep R d x ∧ R.vertOf x = v) ↔ v ≠ R.vertOf d := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact keep_not_hub R d geometry two x hx
  · intro away
    by_cases first : v = R.vertOf (R.alpha d)
    · refine ⟨R.alpha (R.rho (R.alpha (R.rho d))),
        keep_closed R d _ (other_rim_kept R d geometry two nonbase),?_⟩
      exact (retained_rim_source R d geometry two).trans first.symm
    · by_cases second : v = R.vertOf (R.alpha (R.rho d))
      · refine ⟨R.rho (R.alpha (R.rho d)),other_rim_kept R d geometry two nonbase,?_⟩
        exact (R.vert_rho _).trans second.symm
      · obtain ⟨x,source⟩ := vertex_surjective R geometry v
        refine ⟨x,?_,source⟩
        intro missing
        simp only [removed,Finset.mem_insert,Finset.mem_singleton] at missing
        rcases missing with rfl | rfl | rfl | rfl | rfl | rfl
        · exact away source.symm
        · exact first source.symm
        · exact away (source.symm.trans (R.vert_rho _))
        · exact second source.symm
        · exact first (source.symm.trans (R.vert_rho _))
        · exact second (source.symm.trans (outer_edge_target R d geometry two))

def vertexEquiv : EulerianDartDeletion.Vertex R (keep R d) ≃ {v : V // v ≠ R.vertOf d} where
  toFun v := ⟨v.val,(retained_vertex_iff R d geometry two nonbase v.val).mp v.property⟩
  invFun v := ⟨v.val,(retained_vertex_iff R d geometry two nonbase v.val).mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem vertex_count :
    Fintype.card (EulerianDartDeletion.Vertex R (keep R d)) + 1 = Fintype.card V := by
  rw [Fintype.card_congr (vertexEquiv R d geometry two nonbase)]
  simp only [Fintype.card_subtype_compl, Fintype.card_unique]
  omega

theorem induced_adjacency (u v : EulerianDartDeletion.Vertex R (keep R d)) :
    (rotationPrimalGraph (reduced R d geometry two nonbase)).Adj u v ↔
      (rotationPrimalGraph R).Adj u.val v.val := by
  rw [reduced,EulerianDartDeletion.adjacency]
  constructor
  · rintro ⟨x,_hx,src,dst⟩
    exact ⟨x,src,dst⟩
  · rintro ⟨x,src,dst⟩
    by_cases survives : keep R d x
    · exact ⟨x,survives,src,dst⟩
    · have missing : x ∈ removed R d := by simpa only [keep,not_not] using survives
      have uh := (retained_vertex_iff R d geometry two nonbase u.val).mp u.property
      have vh := (retained_vertex_iff R d geometry two nonbase v.val).mp v.property
      simp only [removed,Finset.mem_insert,Finset.mem_singleton] at missing
      rcases missing with rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (uh src.symm)
      · exact False.elim (vh (by simpa only [R.alpha_involutive] using dst.symm))
      · exact False.elim (uh (src.symm.trans (R.vert_rho _)))
      · exact False.elim (vh (by simpa only [R.alpha_involutive,R.vert_rho] using dst.symm))
      · refine ⟨R.alpha (R.rho (R.alpha (R.rho d))),
          keep_closed R d _ (other_rim_kept R d geometry two nonbase),?_,?_⟩
        · exact (retained_rim_source R d geometry two).trans
            ((R.vert_rho _).symm.trans src)
        · rw [R.alpha_involutive,R.vert_rho]
          exact (outer_edge_target R d geometry two).symm.trans dst
      · refine ⟨R.rho (R.alpha (R.rho d)),other_rim_kept R d geometry two nonbase,?_,?_⟩
        · exact (R.vert_rho _).trans ((outer_edge_target R d geometry two).symm.trans src)
        · rw [retained_rim_source R d geometry two]
          simpa only [R.alpha_involutive,R.vert_rho] using dst

/-- A projection used only to route connectivity. The hub goes to its
first neighbour; colours are reconstructed separately. -/
def projectVertex (v : V) : EulerianDartDeletion.Vertex R (keep R d) :=
  if h : v = R.vertOf d then
    ⟨R.vertOf (R.alpha d),(retained_vertex_iff R d geometry two nonbase _).mpr
      (R.no_self_loops d).symm⟩
  else ⟨v,(retained_vertex_iff R d geometry two nonbase _).mpr h⟩

theorem project_value (v : V) (away : v ≠ R.vertOf d) :
    (projectVertex R d geometry two nonbase v).val = v := by
  simp only [projectVertex,dite_eq_right away]

theorem project_hub :
    (projectVertex R d geometry two nonbase (R.vertOf d)).val = R.vertOf (R.alpha d) := by
  simp [projectVertex]

theorem project_surjective : Function.Surjective (projectVertex R d geometry two nonbase) := by
  intro v
  refine ⟨v.val,Subtype.ext ?_⟩
  exact project_value R d geometry two nonbase v.val
    ((retained_vertex_iff R d geometry two nonbase v.val).mp v.property)

theorem projected_hub_edge (v : V) (adjacent : (rotationPrimalGraph R).Adj (R.vertOf d) v) :
    (rotationPrimalGraph (reduced R d geometry two nonbase)).Reachable
      (projectVertex R d geometry two nonbase (R.vertOf d))
      (projectVertex R d geometry two nonbase v) := by
  obtain ⟨x,src,rfl⟩ := adjacent
  have member : x ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt,src]
  rw [two_star R geometry d two] at member
  rcases Finset.mem_insert.mp member with same | member
  · subst x
    have equal : projectVertex R d geometry two nonbase (R.vertOf d) =
        projectVertex R d geometry two nonbase (R.vertOf (R.alpha d)) := by
      apply Subtype.ext
      rw [project_hub,project_value R d geometry two nonbase _ (R.no_self_loops d).symm]
    rw [equal]
  · have same := Finset.mem_singleton.mp member
    subst x
    apply SimpleGraph.Adj.reachable
    apply (induced_adjacency R d geometry two nonbase _ _).mpr
    have away : R.vertOf (R.alpha (R.rho d)) ≠ R.vertOf d := by
      simpa only [R.vert_rho] using (R.no_self_loops (R.rho d)).symm
    rw [project_hub,project_value R d geometry two nonbase _ away]
    exact ⟨R.rho (R.alpha d),R.vert_rho _,outer_edge_target R d geometry two⟩

theorem projected_edge {u v : V} (adjacent : (rotationPrimalGraph R).Adj u v) :
    (rotationPrimalGraph (reduced R d geometry two nonbase)).Reachable
      (projectVertex R d geometry two nonbase u) (projectVertex R d geometry two nonbase v) := by
  by_cases hu : u = R.vertOf d
  · subst u
    exact projected_hub_edge R d geometry two nonbase v adjacent
  · by_cases hv : v = R.vertOf d
    · subst v
      exact (projected_hub_edge R d geometry two nonbase u adjacent.symm).symm
    · apply SimpleGraph.Adj.reachable
      apply (induced_adjacency R d geometry two nonbase _ _).mpr
      rw [project_value R d geometry two nonbase _ hu,
        project_value R d geometry two nonbase _ hv]
      exact adjacent

/-- Connectivity follows by routing paths through the retained rim edge. -/
theorem connected_reduced : (rotationPrimalGraph (reduced R d geometry two nonbase)).Connected := by
  let : Nonempty (EulerianDartDeletion.Vertex R (keep R d)) :=
    ⟨projectVertex R d geometry two nonbase (R.vertOf d)⟩
  constructor
  intro u v
  obtain ⟨a,rfl⟩ := project_surjective R d geometry two nonbase u
  obtain ⟨b,rfl⟩ := project_surjective R d geometry two nonbase v
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (geometry.connected a b)
  induction path with
  | refl => exact .rfl
  | tail _ step ih => exact ih.trans (projected_edge R d geometry two nonbase step)

end
end FourColor.EulerianTwoStar
