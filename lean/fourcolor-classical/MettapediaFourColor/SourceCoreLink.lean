import MettapediaFourColor.NativeCoreLink
import MettapediaFourColor.SourceConnectedFibres
import MettapediaFourColor.SourceDegreeFibre
import MettapediaFourColor.NativeSimpleRealization

/-!
# A native core link lifts to the complete original crossing interface

The cyclic list consists of distinct actual original vertices. Its closing
edge and every other consecutive edge belong to the original graph. Every
original vertex incident to an edge from the core fibre occurs in the list,
and every listed vertex has such an edge. Chords remain unrestricted.
-/
namespace FourColor.SourceCoreLink
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D)
  (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
  {n : ℕ} (count : degree R (R.vertOf d) = n + 3)
  (G : SimpleGraph X) (original : X → V) (onto : Function.Surjective original)
  (observed : G.map original = rotationPrimalGraph R)
  (unique : SourceConnectedFibres.SingleCore original (R.vertOf d))

def vertex (i : Fin (n + 3)) : X := (onto (NativeCoreLink.vertex R d count i)).choose

theorem projected (i : Fin (n + 3)) :
    original (vertex R d count original onto i) = NativeCoreLink.vertex R d count i :=
  (onto (NativeCoreLink.vertex R d count i)).choose_spec

theorem outside (i : Fin (n + 3)) : original (vertex R d count original onto i) ≠ R.vertOf d := by
  rw [projected R d count original onto i]
  exact NativeCoreLink.outside R d count i

include geometry simple in
theorem injective : Function.Injective (vertex R d count original onto) := by
  intro i j same
  apply NativeCoreLink.injective R d geometry simple count
  have equal := congrArg original same
  simpa only [projected] using equal

include geometry observed unique in
theorem adjacent (i : Fin (n + 3)) :
    G.Adj (vertex R d count original onto i) (vertex R d count original onto (i + 1)) := by
  apply (SourceConnectedFibres.outside_adjacency G original (R.vertOf d) unique
    (outside R d count original onto i) (outside R d count original onto (i + 1))).mp
  rw [observed,projected R d count original onto i,
    projected R d count original onto (i + 1)]
  exact NativeCoreLink.adjacent R d geometry count i

include geometry observed unique in
/-- Exact recognition of the entire original exterior interface. -/
theorem boundary_iff (v : X) :
    (original v ≠ R.vertOf d ∧ ∃ u, original u = R.vertOf d ∧ G.Adj u v) ↔
      ∃ i, vertex R d count original onto i = v := by
  constructor
  · rintro ⟨away,u,atCore,edge⟩
    have native : (rotationPrimalGraph R).Adj (R.vertOf d) (original v) := by
      rw [← observed,← atCore]
      exact SimpleGraph.map_adj_apply' edge (by rwa [atCore,ne_comm])
    obtain ⟨i,atVertex⟩ := (NativeCoreLink.complete R d geometry count (original v)).mp native
    refine ⟨i,?_⟩
    rcases unique (vertex R d count original onto i) v
        ((projected R d count original onto i).trans atVertex) with same | atCore
    · exact same
    · exact (outside R d count original onto i atCore).elim
  · rintro ⟨i,rfl⟩
    refine ⟨outside R d count original onto i,?_⟩
    have native := (NativeCoreLink.complete R d geometry count
      (NativeCoreLink.vertex R d count i)).mpr ⟨i,rfl⟩
    rw [← observed,← projected R d count original onto i] at native
    obtain ⟨_,u,v,edge,atCore,atVertex⟩ := native
    have same : v = vertex R d count original onto i := by
      rcases unique v (vertex R d count original onto i) atVertex with same | atCore
      · exact same
      · exact (outside R d count original onto i (atVertex.symm.trans atCore)).elim
    exact ⟨u,atCore,same ▸ edge⟩

include geometry observed unique in
def hom : cycleGraph (n + 3) →g G where
  toFun := vertex R d count original onto
  map_rel' := by
    intro i j edge
    apply (SourceConnectedFibres.outside_adjacency G original (R.vertOf d) unique
      (outside R d count original onto i) (outside R d count original onto j)).mp
    rw [observed,projected R d count original onto i,
      projected R d count original onto j]
    exact (NativeCoreLink.hom R d geometry count).map_rel edge

include geometry observed unique in
def walk : G.Walk (vertex R d count original onto 0) (vertex R d count original onto 0) :=
  (cycleGraph.cycle n).map (hom R d geometry count G original onto observed unique)

include geometry simple observed unique in
theorem isCycle : (walk R d geometry count G original onto observed unique).IsCycle :=
  (cycleGraph.isCycle_cycle).map (injective R d geometry simple count original onto)

include geometry observed unique in
theorem length : (walk R d geometry count G original onto observed unique).length = n + 3 := by
  simp only [walk,Walk.length_map,cycleGraph.length_cycle]

include geometry simple count onto observed unique in
theorem supplied : ∃ h : cycleGraph (n + 3) →g G, Function.Injective h ∧
    ∀ v, (original v ≠ R.vertOf d ∧ ∃ u, original u = R.vertOf d ∧ G.Adj u v) ↔
      ∃ i, h i = v :=
  ⟨hom R d geometry count G original onto observed unique,
    injective R d geometry simple count original onto,
    boundary_iff R d geometry count G original onto observed unique⟩

omit d count unique in
include geometry simple onto observed in
/-- A core is selected from the actual rotation, rather than supplied as
an already recognized circuit. -/
theorem at_core (core : V) (minimum : 3 ≤ degree R core)
    (single : SourceConnectedFibres.SingleCore original core) :
    ∃ n, n + 3 = degree R core ∧
      ∃ h : cycleGraph (n + 3) →g G, Function.Injective h ∧
        ∀ v, (original v ≠ core ∧ ∃ u, original u = core ∧ G.Adj u v) ↔ ∃ i, h i = v := by
  obtain ⟨d,atCore⟩ := EulerianSphere.vertex_surjective R geometry core
  let n := degree R core - 3
  have count : degree R (R.vertOf d) = n + 3 := by rw [atCore]; dsimp [n]; omega
  have unique : SourceConnectedFibres.SingleCore original (R.vertOf d) := by
    rw [atCore]
    exact single
  obtain ⟨h,injective,interface⟩ := supplied R d geometry simple count G original onto
    observed unique
  refine ⟨n,by rw [← count,atCore],h,injective,?_⟩
  intro v
  simpa only [atCore] using interface v

section Degrees
variable [G.LocallyFinite]

include geometry simple observed unique in
theorem native_six_vertex (i : Fin (n + 3))
    (upper : G.degree (vertex R d count original onto i) ≤ 6)
    (six : degree R (NativeCoreLink.vertex R d count i) = 6) :
    G.degree (vertex R d count original onto i) = 6 ∧
      ∃! u, G.Adj (vertex R d count original onto i) u ∧ original u = R.vertOf d := by
  have equal : (G.map original).degree (original (vertex R d count original onto i)) = 6 := by
    have cardinal : Nat.card ((G.map original).neighborSet
        (original (vertex R d count original onto i))) = 6 := by
      rw [observed,projected R d count original onto i,
        Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
      exact (GoertzelV24CubicSmallBoundaryCycle.degree_instance_independent _ _ _).trans
        ((NativeSimpleRealization.degree R simple _).trans six)
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using cardinal
  have near : (G.map original).Adj (original (vertex R d count original onto i))
      (R.vertOf d) := by
    rw [observed,projected R d count original onto i]
    exact ((NativeCoreLink.complete R d geometry count _).mpr ⟨i,rfl⟩).symm
  apply SourceDegreeFibre.native_six G original (R.vertOf d) unique
    (vertex R d count original onto i) (outside R d count original onto i) upper ?_ near
  exact (GoertzelV24CubicSmallBoundaryCycle.degree_instance_independent
    (original (vertex R d count original onto i)) _ _).trans equal

end Degrees

end
end FourColor.SourceCoreLink
