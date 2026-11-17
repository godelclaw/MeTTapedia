import MettapediaFourColor.EulerianDartDeletion

/-!
# The actual three-valent triangular star

Three spokes, their reversed darts and their rim triangle are derived
from the native permutations. Deletion retains every original edge whose
endpoints differ from the hub. No parallel edges are identified.
-/
namespace FourColor.NativeThreeStar

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance]
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

def spoke (i : Fin 3) : R.D := (R.rho ^ i.val) d
def reverse (i : Fin 3) : R.D := R.alpha (spoke R d i)
def rim (i : Fin 3) : R.D := R.rho (reverse R d i)
def neighbour (i : Fin 3) : V := R.vertOf (reverse R d i)
def keep (x : R.D) : Prop := R.vertOf x ≠ R.vertOf d ∧ R.vertOf (R.alpha x) ≠ R.vertOf d
def removed : Finset R.D := Finset.univ.filter (fun x => ¬ keep R d x)

theorem keep_closed (x : R.D) (retained : keep R d x) : keep R d (R.alpha x) := by
  exact ⟨retained.2,by simpa only [R.alpha_involutive] using retained.1⟩

theorem spoke_source (i : Fin 3) : R.vertOf (spoke R d i) = R.vertOf d :=
  EulerianDartDeletion.vertex_pow R i.val d

theorem neighbour_away (i : Fin 3) : neighbour R d i ≠ R.vertOf d := by
  simpa only [neighbour,reverse,spoke_source R d] using (R.no_self_loops (spoke R d i)).symm

variable (geometry : Geometry R) (three : degree R (R.vertOf d) = 3)
include geometry three

theorem period : R.rho (R.rho (R.rho d)) = d := by
  have period := vertex_period R geometry d
  rw [three] at period
  simpa [pow_succ] using period

theorem rotate (i : Fin 3) : R.rho (spoke R d i) = spoke R d (i+1) := by
  have turn := period R d geometry three
  fin_cases i <;> simp [spoke,pow_succ,turn]

theorem spoke_injective : Function.Injective (spoke R d) := by
  intro i j same
  have cyc := vertex_cycle R geometry (R.vertOf d)
  have member : d ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt]
  have value := (cyc.pow_apply_eq_pow_apply member).mp same
  change i.val % degree R (R.vertOf d) = j.val % degree R (R.vertOf d) at value
  rw [three,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at value
  exact Fin.ext value

theorem hub_dart (x : R.D) (source : R.vertOf x = R.vertOf d) :
    ∃ i : Fin 3, spoke R d i = x := by
  have image : Finset.univ.image (spoke R d) = R.dartsAt (R.vertOf d) := by
    apply Finset.eq_of_subset_of_card_le
    · intro e member
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
      simp [RotationSystem.dartsAt,spoke_source]
    · rw [Finset.card_image_of_injective _ (spoke_injective R d geometry three)]
      change degree R (R.vertOf d) ≤ Fintype.card (Fin 3)
      simp [three]
  have member : x ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt,source]
  rw [← image] at member
  obtain ⟨i,_,same⟩ := Finset.mem_image.mp member
  exact ⟨i,same⟩

theorem face_reverse (i : Fin 3) : R.phi (reverse R d i) = spoke R d (i+1) := by
  change R.rho (R.alpha (R.alpha (spoke R d i))) = _
  rw [R.alpha_involutive,rotate R d geometry three]

theorem face_rim (i : Fin 3) : R.phi (rim R d i) = reverse R d (i-1) := by
  have triangle := triangular R geometry (spoke R d i)
  have previous := face_reverse R d geometry three (i-1)
  have cancel : (i-1)+1 = i := by omega
  rw [cancel] at previous
  exact R.phi.injective (triangle.trans previous.symm)

omit geometry three in
theorem rim_source (i : Fin 3) : R.vertOf (rim R d i) = neighbour R d i := R.vert_rho _

theorem rim_target (i : Fin 3) : R.vertOf (R.alpha (rim R d i)) = neighbour R d (i-1) := by
  rw [← R.vert_rho (R.alpha (rim R d i))]
  exact congrArg R.vertOf (face_rim R d geometry three i)

theorem consecutive_distinct (i : Fin 3) : neighbour R d i ≠ neighbour R d (i-1) := by
  have different := R.no_self_loops (rim R d i)
  rwa [rim_source R d,rim_target R d geometry three] at different

theorem neighbour_injective : Function.Injective (neighbour R d) := by
  have h0 := consecutive_distinct R d geometry three 0
  have h1 := consecutive_distinct R d geometry three 1
  have h2 := consecutive_distinct R d geometry three 2
  intro i j same
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact False.elim (h0 same)
    | exact False.elim (h1 same)
    | exact False.elim (h2 same)
    | exact False.elim (h0 same.symm)
    | exact False.elim (h1 same.symm)
    | exact False.elim (h2 same.symm)

theorem keep_rim (i : Fin 3) : keep R d (rim R d i) := by
  exact ⟨(rim_source R d i).symm ▸ neighbour_away R d i,
    (rim_target R d geometry three i).symm ▸ neighbour_away R d (i-1)⟩

theorem removed_spokes : removed R d =
    (Finset.univ.image (spoke R d)) ∪ (Finset.univ.image (reverse R d)) := by
  ext x
  simp only [removed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · intro missing
    by_cases source : R.vertOf x = R.vertOf d
    · obtain ⟨i,rfl⟩ := hub_dart R d geometry three x source
      exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · have target : R.vertOf (R.alpha x) = R.vertOf d := by
        by_contra away
        exact missing ⟨source,away⟩
      obtain ⟨i,same⟩ := hub_dart R d geometry three (R.alpha x) target
      have equal : reverse R d i = x :=
        (congrArg R.alpha same).trans (R.alpha_involutive x)
      exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,equal⟩)
  · rintro (member | member)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
      exact fun retained => retained.1 (spoke_source R d i)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
      exact fun retained => retained.2 (by simp [reverse,R.alpha_involutive,spoke_source])

theorem removed_card : (removed R d).card = 6 := by
  have backwards : Function.Injective (reverse R d) := by
    intro i j same
    exact spoke_injective R d geometry three (R.alpha.injective same)
  have disjoint : Disjoint (Finset.univ.image (spoke R d))
      (Finset.univ.image (reverse R d)) := by
    apply Finset.disjoint_left.mpr
    intro x first second
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp first
    obtain ⟨j,_,equal⟩ := Finset.mem_image.mp second
    have source := congrArg R.vertOf equal
    rw [spoke_source R d] at source
    exact neighbour_away R d j source
  rw [removed_spokes R d geometry three,Finset.card_union_of_disjoint disjoint,
    Finset.card_image_of_injective _ (spoke_injective R d geometry three),
    Finset.card_image_of_injective _ backwards]
  simp

def outer : EulerianDartDeletion.Dart R (keep R d) := ⟨rim R d 0,keep_rim R d geometry three 0⟩

def reduced := EulerianDartDeletion.rotation R (keep R d) (keep_closed R d)
  (outer R d geometry three)

def rimDart (i : Fin 3) : (reduced R d geometry three).D :=
  ⟨rim R d i,keep_rim R d geometry three i⟩

theorem retained_vertex_iff (v : V) :
    (∃ x : R.D, keep R d x ∧ R.vertOf x = v) ↔ v ≠ R.vertOf d := by
  constructor
  · rintro ⟨x,kept,rfl⟩
    exact kept.1
  · intro away
    obtain ⟨x,source⟩ := vertex_surjective R geometry v
    by_cases kept : keep R d x
    · exact ⟨x,kept,source⟩
    · have target : R.vertOf (R.alpha x) = R.vertOf d := by
        by_contra missing
        exact kept ⟨source ▸ away,missing⟩
      obtain ⟨i,equal⟩ := hub_dart R d geometry three (R.alpha x) target
      have reverseEq : reverse R d i = x :=
        (congrArg R.alpha equal).trans (R.alpha_involutive x)
      exact ⟨rim R d i,keep_rim R d geometry three i,
        (rim_source R d i).trans
          ((congrArg R.vertOf reverseEq).trans source)⟩

def vertexEquiv : EulerianDartDeletion.Vertex R (keep R d) ≃ {v : V // v ≠ R.vertOf d} where
  toFun v := ⟨v.val,(retained_vertex_iff R d geometry three v.val).mp v.property⟩
  invFun v := ⟨v.val,(retained_vertex_iff R d geometry three v.val).mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def project (v : V) : EulerianDartDeletion.Vertex R (keep R d) :=
  if h : v = R.vertOf d then
    ⟨neighbour R d 0,(retained_vertex_iff R d geometry three _).mpr (neighbour_away R d 0)⟩
  else ⟨v,(retained_vertex_iff R d geometry three v).mpr h⟩

theorem project_value (v : V) (away : v ≠ R.vertOf d) :
    (project R d geometry three v).val = v := by
  simp only [project,dite_eq_right away]

theorem induced_adjacency (u v : EulerianDartDeletion.Vertex R (keep R d)) :
    (rotationPrimalGraph (reduced R d geometry three)).Adj u v ↔
      (rotationPrimalGraph R).Adj u.val v.val := by
  rw [reduced,EulerianDartDeletion.adjacency]
  constructor
  · rintro ⟨x,_,source,target⟩
    exact ⟨x,source,target⟩
  · rintro ⟨x,source,target⟩
    exact ⟨x,⟨source ▸ (retained_vertex_iff R d geometry three u.val).mp u.property,
      target ▸ (retained_vertex_iff R d geometry three v.val).mp v.property⟩,source,target⟩

end
end FourColor.NativeThreeStar
