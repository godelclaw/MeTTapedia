import MettapediaFourColor.NativeInducedShore

/-!
# The two-seam split has actual smaller native shore maps

Both endpoint-induced shore maps retain every literal edge and inherit
connected spherical rotations. Nonboundary degrees are unchanged. Any
pair of complete shore colourings reconstructs after one palette alignment
on the shared actual edge. Normalization of the digon caps and the hub's
parity accounting remain separate from these raw-shore statements.
-/
namespace FourColor.NativeTwoSeamShores

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (s t : Finset V) (split : Split (rotationPrimalGraph R) Finset.univ s t)
  (shared : s ∩ t = NativeRepeatedCoreSplit.boundary R d)

include shared in
theorem boundary_in_left : NativeRepeatedCoreSplit.boundary R d ⊆ s := by
  rw [← shared]
  exact Finset.inter_subset_left

include shared in
theorem boundary_in_right : NativeRepeatedCoreSplit.boundary R d ⊆ t := by
  rw [← shared]
  exact Finset.inter_subset_right

include split shared in
theorem full_interior (v : V) (member : v ∈ s)
    (outside : v ∉ NativeRepeatedCoreSplit.boundary R d)
    (a : R.D) (source : R.vertOf a = v) : R.vertOf (R.alpha a) ∈ s := by
  have absent : v ∉ t := fun ht => outside (shared ▸ Finset.mem_inter.mpr ⟨member,ht⟩)
  by_contra missing
  have covered : R.vertOf (R.alpha a) ∈ s ∨ R.vertOf (R.alpha a) ∈ t := by
    rw [← Finset.mem_union,split.cover]
    exact Finset.mem_univ _
  exact split.edges member absent (covered.resolve_left missing) missing ⟨a,source,rfl⟩

include geometry split shared in
theorem incident : ∀ v ∈ s, ∃ a : R.D, R.vertOf a = v ∧ R.vertOf (R.alpha a) ∈ s := by
  intro v member
  have hub : R.vertOf d ∈ s := boundary_in_left R d s t shared (Finset.mem_insert_self _ _)
  have core : neighbour R d 0 ∈ s := boundary_in_left R d s t shared
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  by_cases boundary : v ∈ NativeRepeatedCoreSplit.boundary R d
  · rcases (show v = R.vertOf d ∨ v = neighbour R d 0 by
      simpa only [NativeRepeatedCoreSplit.boundary,Finset.mem_insert,Finset.mem_singleton]
        using boundary) with rfl | rfl
    · exact ⟨d,rfl,core⟩
    · exact ⟨R.alpha d,rfl,by simpa only [R.alpha_involutive] using hub⟩
  · obtain ⟨a,source⟩ := vertex_surjective R geometry v
    exact ⟨a,source,full_interior R d s t split shared v member boundary a source⟩

def outer : NativeInducedShore.Dart R s := ⟨d,
  boundary_in_left R d s t shared (Finset.mem_insert_self _ _),
  boundary_in_left R d s t shared (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

def rotation := NativeInducedShore.rotation R s (outer R d s t shared)

include geometry split shared in
theorem connected : (rotationPrimalGraph (rotation R d s t shared)).Connected := by
  apply NativeInducedShore.connected R s (outer R d s t shared)
    (incident R d geometry s t split shared)
  apply CliqueShoreGeometry.connected_left _ split geometry.connected
  rw [shared]
  exact ⟨R.vertOf d,Finset.mem_insert_self _ _⟩

include geometry split shared in
theorem euler : (Fintype.card (NativeInducedShore.Vertex R s) : ℤ) -
    Fintype.card (EulerianDartDeletion.Edge R (NativeInducedShore.keep R s)) +
      Fintype.card (OrbitFace (rotation R d s t shared)) = 2 := by
  apply NativeInducedShore.euler R s geometry (outer R d s t shared)
    (incident R d geometry s t split shared)
  apply CliqueShoreGeometry.connected_left _ split geometry.connected
  rw [shared]
  exact ⟨R.vertOf d,Finset.mem_insert_self _ _⟩

include geometry split shared in
theorem strict_darts : Fintype.card (rotation R d s t shared).D < Fintype.card R.D := by
  obtain ⟨v,missing⟩ : ∃ v, v ∉ s := by
    by_contra none
    push Not at none
    have all := Finset.eq_univ_of_forall none
    have strict := split.left_strict
    rw [all] at strict
    exact (lt_irrefl _ strict)
  obtain ⟨a,source⟩ := vertex_surjective R geometry v
  exact NativeInducedShore.strict_darts R s (outer R d s t shared) a (source ▸ missing)

include geometry split shared in
theorem degree_unchanged (v : NativeInducedShore.Vertex R s)
    (outside : v.val ∉ NativeRepeatedCoreSplit.boundary R d) :
    EulerianSphere.degree (rotation R d s t shared) v = EulerianSphere.degree R v.val := by
  apply NativeInducedShore.degree_unchanged R s (outer R d s t shared) v
  intro a source
  exact full_interior R d s t split shared v.val
    ((NativeInducedShore.vertexEquiv R s (incident R d geometry s t split shared) v).property)
    outside a source

include geometry split shared in
def colouringOn {C : Type*}
    (colour : (rotationPrimalGraph (rotation R d s t shared)).Coloring C) :
    ColouringOn (rotationPrimalGraph R) s C := by
  let iso := NativeInducedShore.graphIso R s (outer R d s t shared)
    (incident R d geometry s t split shared)
  exact SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun adjacent => colour.valid (iso.symm.map_rel_iff.mpr adjacent))

include geometry split shared in
theorem reconstruct {C : Type*}
    (a : (rotationPrimalGraph (rotation R d s t shared)).Coloring C)
    (b : (rotationPrimalGraph (rotation R d t s
      (Finset.inter_comm t s |>.trans shared))).Coloring C) :
    ∃ p : Equiv.Perm C, ∃ full : (rotationPrimalGraph R).Coloring C,
      (∀ v : NativeInducedShore.Vertex R s, full v.val = a v) ∧
      (∀ v : NativeInducedShore.Vertex R t, full v.val = p (b v)) := by
  let reverse := CliqueShoreGeometry.reverse_split _ split
  have shared' : t ∩ s = NativeRepeatedCoreSplit.boundary R d :=
    (Finset.inter_comm t s).trans shared
  obtain ⟨p,whole,left,right⟩ := CliqueSeparatorColouring.reconstruct _ split
    (colouringOn R d geometry s t split shared a)
    (colouringOn R d geometry t s reverse shared' b)
  let full : (rotationPrimalGraph R).Coloring C :=
    SimpleGraph.Coloring.mk (fun v => whole ⟨v,Finset.mem_univ _⟩)
      (fun adjacent => whole.valid adjacent)
  refine ⟨p,full,?_,?_⟩
  · intro v
    exact left v.val (NativeInducedShore.vertexEquiv R s
      (incident R d geometry s t split shared) v).property
  · intro v
    exact right v.val (NativeInducedShore.vertexEquiv R t
      (incident R d geometry t s reverse shared') v).property

end
end FourColor.NativeTwoSeamShores
