import MettapediaFourColor.NativeDiskStellation
import MettapediaFourColor.SimplicialSphericalPruning

/-!
# A uniform spherical cone over an actual triangular disk

Stellate the actual faces, then remove just the inner triangular apices.
The retained graph consists of the complete old disk and one apex joined
to its exact outer boundary. The construction preserves spherical geometry
and complete old colouring witnesses without choosing boundary colours.
-/
namespace FourColor.NativeDiskCone

open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24StellarRotationSystem GoertzelV24StellarSubdivision
open TriangularDiskDouble EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def oldEmbedding : rotationPrimalGraph R ↪g NativeDiskStellation.graph R where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := NativeDiskStellation.old_adj R

def vertices : Finset (StellarVertex R) :=
  Finset.univ.map (oldEmbedding R).toEmbedding ∪ {Sum.inr (outer R)}

abbrev Vertex := ↥(vertices R : Set (StellarVertex R))
abbrev graph := (NativeDiskStellation.graph R).induce (vertices R : Set (StellarVertex R))

theorem old_member (v : V) : Sum.inl v ∈ vertices R :=
  Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩)

theorem apex_member : Sum.inr (outer R) ∈ vertices R :=
  Finset.mem_union_right _ (Finset.mem_singleton_self _)

def old (v : V) : Vertex R := ⟨Sum.inl v,old_member R v⟩
def apex : Vertex R := ⟨Sum.inr (outer R),apex_member R⟩

theorem old_injective : Function.Injective (old R) := by
  intro a b same
  exact Sum.inl_injective (congrArg Subtype.val same)

theorem old_ne_apex (v : V) : old R v ≠ apex R := by
  intro same
  cases congrArg Subtype.val same

theorem exhaustive (v : Vertex R) : (∃ w, old R w = v) ∨ v = apex R := by
  rcases Finset.mem_union.mp v.property with before | atApex
  · obtain ⟨w,_,same⟩ := Finset.mem_map.mp before
    exact Or.inl ⟨w,Subtype.ext same⟩
  · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp atApex))

theorem vertex_count : (vertices R).card = Fintype.card V + 1 := by
  have separate : Disjoint (Finset.univ.map (oldEmbedding R).toEmbedding)
      ({Sum.inr (outer R)} : Finset (StellarVertex R)) := by
    apply Finset.disjoint_left.mpr
    intro v first second
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp first
    have impossible := Finset.mem_singleton.mp second
    cases impossible
  rw [vertices,Finset.card_union_of_disjoint separate,Finset.card_map,Finset.card_univ,
    Finset.card_singleton]

theorem carrier_count : Fintype.card (Vertex R) = Fintype.card V + 1 := by
  calc
    _ = (vertices R).card := Fintype.card_coe _
    _ = _ := vertex_count R

variable (disk : DiskGeometry R) (simple : NativeSimpleCore.Simple R)

include disk simple in
theorem exists_sphere (large : 3 ≤ Fintype.card V) :
    ∃ data : SimpleGraphDartRotation.Data (graph R),
      SphericalSixStarSupply.Sphere _ data := by
  apply SimplicialSphericalPruning.retained (NativeDiskStellation.graph R)
    (NativeDiskStellation.data R disk simple) (NativeDiskStellation.sphere R disk simple)
  · rw [vertex_count]
    omega
  · intro v missing
    rcases v with v | f
    · exact (missing (old_member R v)).elim
    · have inner : f ≠ outer R := by
        intro same
        exact missing (same.symm ▸ apex_member R)
      exact ⟨NativeDiskStellation.neighbours R f,
        NativeDiskStellation.neighbours_clique R disk f inner,
        NativeDiskStellation.neighbours_small R disk f inner,
        NativeDiskStellation.neighbours_cover R f⟩

def data (large : 3 ≤ Fintype.card V) : SimpleGraphDartRotation.Data (graph R) :=
  (exists_sphere R disk simple large).choose

theorem sphere (large : 3 ≤ Fintype.card V) :
    SphericalSixStarSupply.Sphere (graph R) (data R disk simple large) :=
  (exists_sphere R disk simple large).choose_spec

theorem old_adj (u v : V) : (graph R).Adj (old R u) (old R v) ↔
    (rotationPrimalGraph R).Adj u v := NativeDiskStellation.old_adj R

theorem apex_adj (v : V) : (graph R).Adj (apex R) (old R v) ↔ boundary R v := by
  constructor
  · intro adjacent
    have member := NativeDiskStellation.neighbours_cover R (outer R) (Sum.inl v) adjacent
    obtain ⟨d,onFace,same⟩ := Finset.mem_image.mp member
    have target : R.vertOf (R.alpha d) = v := Sum.inl_injective same
    exact ⟨R.phi d,(dartOrbitFace_phi_eq R d).trans
      ((mem_orbitFaceDarts_iff _ _ _).mp onFace),(R.vert_rho _).trans target⟩
  · rintro ⟨d,face,source⟩
    let q := R.phi.symm d
    have back : R.phi q = d := R.phi.apply_symm_apply d
    have sameFace := dartOrbitFace_phi_eq R q
    rw [back] at sameFace
    have onFace : dartOrbitFace R q = outer R := sameFace.symm.trans face
    refine ⟨rim q,congrArg Sum.inr onFace,?_⟩
    change Sum.inl (R.vertOf (R.alpha q)) = Sum.inl v
    apply congrArg Sum.inl
    have next : R.vertOf (R.phi q) = R.vertOf (R.alpha q) := R.vert_rho _
    rw [back,source] at next
    exact next.symm

include disk in
theorem apex_degree : (graph R).degree (apex R) =
    (orbitFaceDarts R (outer R)).card := by
  let point (d : OuterDart R) : Vertex R := old R (R.vertOf d.val)
  have injective : Function.Injective point := by
    intro a b same
    apply disk.outer_simple
    exact old_injective R same
  have equality : (graph R).neighborFinset (apex R) = Finset.univ.image point := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    constructor
    · intro adjacent
      rcases exhaustive R w with ⟨v,rfl⟩ | rfl
      · obtain ⟨d,face,source⟩ := (apex_adj R v).mp adjacent
        exact Finset.mem_image.mpr ⟨⟨d,face⟩,Finset.mem_univ _,congrArg (old R) source⟩
      · exact (adjacent.ne rfl).elim
    · rintro member
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp member
      exact (apex_adj R _).mpr ⟨d.val,d.property,rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,equality,
    Finset.card_image_of_injective _ injective,Finset.card_univ,outer_dart_count]

def retainedColouring {Palette : Type*} (colour : (graph R).Coloring Palette) :
    (rotationPrimalGraph R).Coloring Palette :=
  .mk (fun v => colour (old R v)) (fun edge => colour.valid ((old_adj R _ _).mpr edge))

end
end FourColor.NativeDiskCone
