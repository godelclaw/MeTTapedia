import MettapediaFourColor.NativeThreeStarDegrees
import MettapediaFourColor.NativeThreeStarColouring

/-!
# Actual joint deletion data for independent three-valent vertices

Successive native three-star deletions retain spherical geometry and
original dart identities. Exact degree loss counts removed neighbours,
and every complete smaller colouring restores one complete original
field without changing the retained vertex values.
-/
namespace FourColor.NativeEarBatch

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

structure Form {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : RotationSystem.{0, 0, 0} V E) (removed : Finset V) where
  Vertex : Type
  Edge : Type
  [vertices : Fintype Vertex]
  [vertexEq : DecidableEq Vertex]
  [edges : Fintype Edge]
  [edgeEq : DecidableEq Edge]
  map : RotationSystem.{0, 0, 0} Vertex Edge
  geometry : Geometry map
  vertexMap : Vertex → V
  vertexInjective : Function.Injective vertexMap
  survives : ∀ v, vertexMap v ∉ removed
  covers : ∀ v, v ∉ removed → ∃ w, vertexMap w = v
  projection : map.D → R.D
  injective : Function.Injective projection
  edge_preserved : ∀ d, projection (map.alpha d) = R.alpha (projection d)
  source_preserved : ∀ d, vertexMap (map.vertOf d) = R.vertOf (projection d)
  adjacency : ∀ u v, (rotationPrimalGraph map).Adj u v ↔
    (rotationPrimalGraph R).Adj (vertexMap u) (vertexMap v)
  degree_balance : ∀ v, degree map v +
    (removed.filter (fun u => (rotationPrimalGraph R).Adj u (vertexMap v))).card =
      degree R (vertexMap v)
  dart_count : Fintype.card map.D + 6 * removed.card = Fintype.card R.D
  reconstruct : ∀ colour : (rotationPrimalGraph map).Coloring (Fin 4),
    ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
      ∀ v, full (vertexMap v) = colour v

attribute [instance] Form.vertices Form.vertexEq Form.edges Form.edgeEq

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

def identity (geometry : Geometry R) : Form R ∅ where
  Vertex := V
  Edge := E
  map := R
  geometry := geometry
  vertexMap := id
  vertexInjective := Function.injective_id
  survives := by simp
  covers := fun v _ => ⟨v,rfl⟩
  projection := id
  injective := Function.injective_id
  edge_preserved := fun _ => rfl
  source_preserved := fun _ => rfl
  adjacency := fun _ _ => Iff.rfl
  degree_balance := by simp
  dart_count := by simp
  reconstruct := fun colour => ⟨colour,fun _ => rfl⟩

variable (d : R.D) (geometry : Geometry R) (three : degree R (R.vertOf d) = 3)
local notation "S" => NativeThreeStar.reduced R d geometry three

def lift (remaining : Finset V) : Finset (EulerianDartDeletion.Vertex R (keep R d)) :=
  Finset.univ.filter (fun v => v.val ∈ remaining)

include geometry three in
theorem lift_card (remaining : Finset V) (absent : R.vertOf d ∉ remaining) :
    (lift R d remaining).card = remaining.card := by
  apply Finset.card_bij (fun v _ => v.val)
  · intro v member
    exact (Finset.mem_filter.mp member).2
  · intro a _ b _ same
    exact Subtype.ext same
  · intro v member
    have away : v ≠ R.vertOf d := fun same => absent (same ▸ member)
    let w : EulerianDartDeletion.Vertex R (keep R d) :=
      ⟨v,(retained_vertex_iff R d geometry three v).mpr away⟩
    exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,member⟩,rfl⟩

theorem lift_neighbour_count (remaining : Finset V) (absent : R.vertOf d ∉ remaining)
    (v : EulerianDartDeletion.Vertex R (keep R d)) :
    ((lift R d remaining).filter (fun u => (rotationPrimalGraph S).Adj u v)).card =
      (remaining.filter (fun u => (rotationPrimalGraph R).Adj u v.val)).card := by
  apply Finset.card_bij (fun u _ => u.val)
  · intro u member
    obtain ⟨kept,edge⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp kept).2,
      (NativeThreeStar.induced_adjacency R d geometry three u v).mp edge⟩
  · intro a _ b _ same
    exact Subtype.ext same
  · intro u member
    obtain ⟨mem,edge⟩ := Finset.mem_filter.mp member
    have away : u ≠ R.vertOf d := fun same => absent (same ▸ mem)
    let w : EulerianDartDeletion.Vertex R (keep R d) :=
      ⟨u,(retained_vertex_iff R d geometry three u).mpr away⟩
    exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩,
      (NativeThreeStar.induced_adjacency R d geometry three w v).mpr edge⟩,rfl⟩

def prepend (remaining : Finset V) (absent : R.vertOf d ∉ remaining)
    (next : Form (S) (lift R d remaining)) : Form R (insert (R.vertOf d) remaining) where
  Vertex := next.Vertex
  Edge := next.Edge
  map := next.map
  geometry := next.geometry
  vertexMap := fun v => (next.vertexMap v).val
  vertexInjective := Subtype.val_injective.comp next.vertexInjective
  survives := by
    intro v member
    rcases Finset.mem_insert.mp member with atHub | other
    · exact (retained_vertex_iff R d geometry three (next.vertexMap v).val).mp
        (next.vertexMap v).property atHub
    · exact next.survives v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,other⟩)
  covers := by
    intro v away
    have notHub : v ≠ R.vertOf d := fun same => away (Finset.mem_insert.mpr (Or.inl same))
    have notOther : v ∉ remaining := fun member => away (Finset.mem_insert.mpr (Or.inr member))
    let w : EulerianDartDeletion.Vertex R (keep R d) :=
      ⟨v,(retained_vertex_iff R d geometry three v).mpr notHub⟩
    obtain ⟨x,value⟩ := next.covers w (by simpa only [lift,Finset.mem_filter,
      Finset.mem_univ,true_and] using notOther)
    exact ⟨x,congrArg Subtype.val value⟩
  projection := fun d => (next.projection d).val
  injective := Subtype.val_injective.comp next.injective
  edge_preserved := fun x => congrArg Subtype.val (next.edge_preserved x)
  source_preserved := fun x => congrArg Subtype.val (next.source_preserved x)
  adjacency := fun u v => (next.adjacency u v).trans
    (NativeThreeStar.induced_adjacency R d geometry three (next.vertexMap u) (next.vertexMap v))
  degree_balance := by
    intro v
    have first := NativeThreeStar.degree_loss R d geometry three (next.vertexMap v)
    have rest := next.degree_balance v
    rw [lift_neighbour_count R d geometry three remaining absent] at rest
    have absentFiltered : R.vertOf d ∉ remaining.filter
        (fun u => (rotationPrimalGraph R).Adj u (next.vertexMap v).val) :=
      fun member => absent (Finset.mem_filter.mp member).1
    have count : ((insert (R.vertOf d) remaining).filter
        (fun u => (rotationPrimalGraph R).Adj u (next.vertexMap v).val)).card =
        (remaining.filter (fun u => (rotationPrimalGraph R).Adj u (next.vertexMap v).val)).card +
          (if (rotationPrimalGraph R).Adj (R.vertOf d) (next.vertexMap v).val then 1 else 0) := by
      split_ifs with near <;> simp [Finset.filter_insert,near,absentFiltered]
    rw [count]
    omega
  dart_count := by
    have first := NativeThreeStar.dart_count R d geometry three
    have rest := next.dart_count
    rw [lift_card R d geometry three remaining absent] at rest
    rw [Finset.card_insert_of_notMem absent]
    omega
  reconstruct := by
    intro colour
    obtain ⟨middle,restoreRest⟩ := next.reconstruct colour
    obtain ⟨full,restoreFirst⟩ := NativeThreeStar.reconstruct R d geometry three middle
    exact ⟨full,fun v => (restoreFirst (next.vertexMap v)).trans (restoreRest v)⟩

end
end FourColor.NativeEarBatch
