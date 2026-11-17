import MettapediaFourColor.NativeThreeStarFaces

/-!
# Spherical geometry after native three-valent deletion

Every surviving edge is an original edge. Paths through the deleted hub
reroute through its complete rim triangle. Exact vertex, dart and face
counts then preserve spherical Euler balance.
-/
namespace FourColor.NativeThreeStar

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open EulerianSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)

local notation "S" => reduced R d geometry three
include geometry three

theorem vertex_count : Fintype.card (EulerianDartDeletion.Vertex R (keep R d)) + 1 =
    Fintype.card V := by
  rw [Fintype.card_congr (vertexEquiv R d geometry three)]
  simp only [Fintype.card_subtype_compl,Fintype.card_unique]
  have positive : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨R.vertOf d⟩
  omega

theorem dart_count : Fintype.card (S).D + 6 = Fintype.card R.D := by
  have count : Fintype.card (S).D = (removed R d)ᶜ.card :=
    Fintype.card_of_subtype _ (fun x => by simp [removed])
  have total := Finset.card_compl_add_card (removed R d)
  rw [← count,removed_card R d geometry three] at total
  exact total

theorem strict_darts : Fintype.card (S).D < Fintype.card R.D := by
  have decrease := dart_count R d geometry three
  omega

theorem rim_edge (i : Fin 3) :
    (rotationPrimalGraph R).Adj (neighbour R d i) (neighbour R d (i-1)) :=
  ⟨rim R d i,rim_source R d i,rim_target R d geometry three i⟩

theorem neighbour_adj (i j : Fin 3) (different : i ≠ j) :
    (rotationPrimalGraph R).Adj (neighbour R d i) (neighbour R d j) := by
  have h0 := rim_edge R d geometry three 0
  have h1 := rim_edge R d geometry three 1
  have h2 := rim_edge R d geometry three 2
  fin_cases i <;> fin_cases j
  all_goals first
    | exact False.elim (different rfl)
    | exact h0
    | exact h1
    | exact h2
    | exact h0.symm
    | exact h1.symm
    | exact h2.symm

theorem project_hub_value : (project R d geometry three (R.vertOf d)).val = neighbour R d 0 := by
  simp [project]

theorem project_surjective : Function.Surjective (project R d geometry three) := by
  intro v
  exact ⟨v.val,Subtype.ext (project_value R d geometry three v.val
    ((retained_vertex_iff R d geometry three v.val).mp v.property))⟩

theorem projected_hub_edge (v : V) (edge : (rotationPrimalGraph R).Adj (R.vertOf d) v) :
    (rotationPrimalGraph S).Reachable (project R d geometry three (R.vertOf d))
      (project R d geometry three v) := by
  obtain ⟨x,source,target⟩ := edge
  obtain ⟨i,rfl⟩ := hub_dart R d geometry three x source
  have same : v = neighbour R d i := target.symm
  rw [same]
  by_cases first : i = 0
  · subst i
    have equal : project R d geometry three (R.vertOf d) =
        project R d geometry three (neighbour R d 0) := by
      apply Subtype.ext
      rw [project_hub_value,project_value R d geometry three _ (neighbour_away R d 0)]
    rw [equal]
  · apply SimpleGraph.Adj.reachable
    apply (induced_adjacency R d geometry three _ _).mpr
    rw [project_hub_value,project_value R d geometry three _ (neighbour_away R d i)]
    exact neighbour_adj R d geometry three 0 i (Ne.symm first)

theorem projected_edge {u v : V} (edge : (rotationPrimalGraph R).Adj u v) :
    (rotationPrimalGraph S).Reachable (project R d geometry three u)
      (project R d geometry three v) := by
  by_cases hu : u = R.vertOf d
  · subst u
    exact projected_hub_edge R d geometry three v edge
  · by_cases hv : v = R.vertOf d
    · subst v
      exact (projected_hub_edge R d geometry three u edge.symm).symm
    · apply SimpleGraph.Adj.reachable
      apply (induced_adjacency R d geometry three _ _).mpr
      rwa [project_value R d geometry three u hu,project_value R d geometry three v hv]

theorem connected_reduced : (rotationPrimalGraph S).Connected := by
  let : Nonempty (EulerianDartDeletion.Vertex R (keep R d)) :=
    ⟨project R d geometry three (R.vertOf d)⟩
  constructor
  intro u v
  obtain ⟨a,rfl⟩ := project_surjective R d geometry three u
  obtain ⟨b,rfl⟩ := project_surjective R d geometry three v
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (geometry.connected a b)
  induction path with
  | refl => exact .rfl
  | tail _ step ih => exact ih.trans (projected_edge R d geometry three step)

theorem degree_balance (v : EulerianDartDeletion.Vertex R (keep R d)) :
    degree S v + ((removed R d).filter fun x => R.vertOf x = v.val).card = degree R v.val := by
  rw [reduced,EulerianDartDeletion.degree_eq]
  have split := Finset.card_filter_add_card_filter_not (s := R.dartsAt v.val) (keep R d)
  have kept : (R.dartsAt v.val).filter (keep R d) =
      Finset.univ.filter (fun x : R.D => keep R d x ∧ R.vertOf x = v.val) := by
    ext x
    simp [RotationSystem.dartsAt,and_comm]
  have erased : (R.dartsAt v.val).filter (fun x => ¬ keep R d x) =
      (removed R d).filter (fun x => R.vertOf x = v.val) := by
    ext x
    simp [RotationSystem.dartsAt,removed,and_comm]
  rw [kept,erased] at split
  exact split

theorem sphere_reduced : Geometry S := by
  have vertices := vertex_count R d geometry three
  have darts := dart_count R d geometry three
  have old := EulerianSphere.curvature R geometry
  have degrees : (∑ v : V, (degree R v : ℤ)) = Fintype.card R.D := by
    exact_mod_cast EulerianSphere.sum_degrees R
  rw [Finset.sum_sub_distrib,degrees] at old
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at old
  have faces : Fintype.card (S).D = 3 * Fintype.card (OrbitFace S) := by
    calc
      _ = ∑ f : OrbitFace S, (orbitFaceDarts S f).card :=
        (sum_card_orbitFaceDarts_eq_card_darts S).symm
      _ = ∑ _f : OrbitFace S, 3 := Finset.sum_congr rfl
        (fun f _ => triangles_reduced R d geometry three f)
      _ = _ := by simp [Nat.mul_comm]
  have edges := (S).card_darts_eq_twice_card_edges
  exact {
    connected := connected_reduced R d geometry three
    cyclic := EulerianDartDeletion.cyclic R (keep R d) (keep_closed R d) geometry
      (outer R d geometry three)
    euler := by omega
    triangles := triangles_reduced R d geometry three }

end
end FourColor.NativeThreeStar
