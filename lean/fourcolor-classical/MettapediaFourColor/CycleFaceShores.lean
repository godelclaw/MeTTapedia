import MettapediaFourColor.NativeSphericalCycleCut
import MettapediaFourColor.IntrinsicSphericalAssembly

/-!
# Source vertex shores from actual face-side observations

Away from a cycle, all face observations around a source vertex agree.
The two shores therefore overlap precisely in the cycle vertices and have
no edge between their exclusive interiors. For a triangle, actual witnesses
on both sides supply a proper clique split and its native spherical cuts.
-/
namespace FourColor.CycleFaceShores

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  {root : V} (p : G.Walk root root) (side : OrbitFace rotation.toRotationSystem → Prop)
  (separates : ∀ d : G.Dart, d.edge ∈ p.edges ↔
    (side (dartOrbitFace rotation.toRotationSystem d) ∧
      ¬ side (dartOrbitFace rotation.toRotationSystem d.symm)) ∨
    (side (dartOrbitFace rotation.toRotationSystem d.symm) ∧
      ¬ side (dartOrbitFace rotation.toRotationSystem d)))

local notation "R" => rotation.toRotationSystem

def rim : Finset V := p.support.toFinset
def left : Finset V := Finset.univ.filter (fun v => v ∈ rim p ∨
  ∃ d : G.Dart, d.fst = v ∧ side (dartOrbitFace R d))
def right : Finset V := Finset.univ.filter (fun v => v ∈ rim p ∨
  ∃ d : G.Dart, d.fst = v ∧ ¬ side (dartOrbitFace R d))

include separates in
theorem off_edge (d : G.Dart) (absent : d.edge ∉ p.edges) :
    side (dartOrbitFace R d) ↔ side (dartOrbitFace R d.symm) := by
  have missing := (separates d).not.mp absent
  by_cases a : side (dartOrbitFace R d) <;>
    by_cases b : side (dartOrbitFace R d.symm) <;> simp_all

include separates in
theorem off_rho (d : G.Dart) (outside : d.fst ∉ rim p) :
    side (dartOrbitFace R ((R).rho d)) ↔ side (dartOrbitFace R d) := by
  have absent : d.edge ∉ p.edges := fun member => outside
    (List.mem_toFinset.mpr (p.fst_mem_support_of_mem_edges member))
  have face := dartOrbitFace_phi_eq R d.symm
  change dartOrbitFace R ((R).rho d) = dartOrbitFace R d.symm at face
  rw [face]
  exact (off_edge rotation p side separates d absent).symm

include sphere separates in
theorem constant (d e : G.Dart) (same : d.fst = e.fst) (outside : d.fst ∉ rim p) :
    side (dartOrbitFace R d) ↔ side (dartOrbitFace R e) := by
  have cycle := (EulerianSphere.ofSimple rotation sphere).cyclic d e same
  obtain ⟨n,rfl⟩ := cycle.exists_nat_pow_eq
  clear same cycle
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    have source : (((R).rho ^ n) d).fst = d.fst := EulerianDartDeletion.vertex_pow R n d
    exact ih.trans (off_rho rotation p side separates _ (source ▸ outside)).symm

include sphere separates in
theorem intersection : left rotation p side ∩ right rotation p side = rim p := by
  ext v
  simp only [left,right,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,k⟩
    by_contra outside
    obtain ⟨d,hd,inside⟩ := h.resolve_left outside
    obtain ⟨e,he,notInside⟩ := k.resolve_left outside
    exact notInside ((constant rotation sphere p side separates d e (hd.trans he.symm)
      (hd ▸ outside)).mp inside)
  · intro member
    exact ⟨Or.inl member,Or.inl member⟩

include sphere in
theorem cover : left rotation p side ∪ right rotation p side = Finset.univ := by
  ext v
  simp only [Finset.mem_union,Finset.mem_univ,iff_true,left,right,Finset.mem_filter,true_and]
  obtain ⟨d,source⟩ :=
    EulerianSphere.vertex_surjective R (EulerianSphere.ofSimple rotation sphere) v
  by_cases inside : side (dartOrbitFace R d)
  · exact Or.inl (Or.inr ⟨d,source,inside⟩)
  · exact Or.inr (Or.inr ⟨d,source,inside⟩)

include sphere separates in
theorem no_cross {u v : V} (ul : u ∈ left rotation p side) (ur : u ∉ right rotation p side)
    (vr : v ∈ right rotation p side) (vl : v ∉ left rotation p side) : ¬ G.Adj u v := by
  have outsideU : u ∉ rim p := fun member => ur (by simp [right,member])
  have outsideV : v ∉ rim p := fun member => vl (by simp [left,member])
  obtain ⟨a,sourceA,inside⟩ := ((Finset.mem_filter.mp ul).2).resolve_left outsideU
  obtain ⟨b,sourceB,notInside⟩ := ((Finset.mem_filter.mp vr).2).resolve_left outsideV
  intro edge
  let d : G.Dart := ⟨(u,v),edge⟩
  have di := (constant rotation sphere p side separates a d sourceA (sourceA ▸ outsideU)).mp inside
  have de := (constant rotation sphere p side separates b d.symm
    sourceB (sourceB ▸ outsideV)).not.mp notInside
  have member := (separates d).mpr (Or.inl ⟨di,de⟩)
  exact outsideU (List.mem_toFinset.mpr (p.fst_mem_support_of_mem_edges member))

include sphere separates in
theorem left_iff (d : G.Dart) (outside : d.fst ∉ rim p) :
    d.fst ∈ left rotation p side ↔ side (dartOrbitFace R d) := by
  constructor
  · intro member
    obtain ⟨e,source,inside⟩ := ((Finset.mem_filter.mp member).2).resolve_left outside
    exact (constant rotation sphere p side separates e d source (source ▸ outside)).mp inside
  · intro inside
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨d,rfl,inside⟩⟩

include sphere separates in
theorem right_iff (d : G.Dart) (outside : d.fst ∉ rim p) :
    d.fst ∈ right rotation p side ↔ ¬ side (dartOrbitFace R d) := by
  constructor
  · intro member
    obtain ⟨e,source,notInside⟩ := ((Finset.mem_filter.mp member).2).resolve_left outside
    exact (constant rotation sphere p side separates e d source (source ▸ outside)).not.mp notInside
  · intro notInside
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨d,rfl,notInside⟩⟩

include sphere separates in
theorem proper_split (clique : G.IsClique (rim p : Set V)) (small : (rim p).card ≤ 3)
    (a b : G.Dart) (aoff : a.fst ∉ rim p) (boff : b.fst ∉ rim p)
    (inside : side (dartOrbitFace R a)) (outside : ¬ side (dartOrbitFace R b)) :
    Split G Finset.univ (left rotation p side) (right rotation p side) := by
  have missingLeft : b.fst ∉ left rotation p side := fun member =>
    outside ((left_iff rotation sphere p side separates b boff).mp member)
  have missingRight : a.fst ∉ right rotation p side := fun member =>
    ((right_iff rotation sphere p side separates a aoff).mp member) inside
  refine ⟨Finset.subset_univ _,Finset.subset_univ _,cover rotation sphere p side,?_,?_,?_,?_,?_⟩
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun same => missingLeft (same.symm ▸ Finset.mem_univ _)⟩)
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun same => missingRight (same.symm ▸ Finset.mem_univ _)⟩)
  · simpa only [intersection rotation sphere p side separates] using clique
  · simpa only [intersection rotation sphere p side separates] using small
  · intro u v ul ur vr vl
    exact no_cross rotation sphere p side separates ul ur vr vl

end
end FourColor.CycleFaceShores
