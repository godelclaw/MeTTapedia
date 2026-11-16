import MettapediaFourColor.InducedAnnulusSeparation

/-!
# The annular complement budget from actual source degrees

Removed vertices are six-valent. Exactly two neighbours are lost at each
vertex of the two disjoint boundary rings, and none elsewhere. Summing
these actual degrees and the source's spherical Euler identity supplies
the complement budget; its size and its connectedness are not assumed.
-/
namespace FourColor.InducedAnnulusBudget
open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
  (port : Bool × I ↪ ↥s)

def boundary : Finset ↥s := Finset.univ.image port

theorem boundary_card : (boundary s port).card = 2*Fintype.card I := by
  rw [boundary,Finset.card_image_of_injective _ port.injective]
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_bool]

variable (degrees : ∀ v : ↥s, G.degree v.val = (G.induce (s : Set V)).degree v+
  if v ∈ boundary s port then 2 else 0)

include degrees in
theorem kept_sum : (∑ v : ↥s, G.degree v.val) =
    Fintype.card (G.induce (s : Set V)).Dart+4*Fintype.card I := by
  calc
    _ = ∑ v : ↥s, ((G.induce (s : Set V)).degree v+
        if v ∈ boundary s port then 2 else 0) := Finset.sum_congr rfl (fun v _ => degrees v)
    _ = (∑ v : ↥s, (G.induce (s : Set V)).degree v)+
        ∑ v : ↥s, if v ∈ boundary s port then 2 else 0 := Finset.sum_add_distrib
    _ = Fintype.card (G.induce (s : Set V)).Dart+2*(boundary s port).card := by
      have transfer : (∑ v : ↥s, (G.induce (s : Set V)).degree v) =
          ∑ v : (s : Set V), (G.induce (s : Set V)).degree v :=
        Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
      rw [transfer,← (G.induce (s : Set V)).dart_card_eq_sum_degrees]
      simp [Nat.mul_comm]
      apply congrArg Finset.card
      exact Finset.inter_eq_right.mpr (fun v _ => Finset.mem_attach s v)
    _ = _ := by rw [boundary_card]; ring

include degrees in
theorem budget (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
    (removed : ∀ v, v ∉ s → G.degree v = 6) :
    Fintype.card (G.induce (s : Set V)).Dart+4*Fintype.card I+12 = 6*Fintype.card ↥s := by
  have split := s.sum_add_sum_compl (fun v => G.degree v)
  have gone : (∑ v ∈ sᶜ, G.degree v) = 6*sᶜ.card := by
    calc
      _ = ∑ _v ∈ sᶜ, 6 := Finset.sum_congr rfl
        (fun v hv => removed v (Finset.mem_compl.mp hv))
      _ = _ := by simp [Nat.mul_comm]
  have kept := kept_sum G s port degrees
  have compatible : (∑ v : ↥s, G.degree v.val) = ∑ v ∈ s, G.degree v :=
    Finset.sum_attach s (fun v => G.degree v)
  rw [compatible] at kept
  rw [gone,kept,← G.dart_card_eq_sum_degrees] at split
  have card := Finset.card_compl_add_card s
  let R := rotation.toRotationSystem
  have triangles := EulerianSphere.dart_count R (EulerianSphere.ofSimple rotation sphere)
  have edges := R.card_darts_eq_twice_card_edges
  have euler := sphere.euler
  change Fintype.card G.Dart = 3*Fintype.card (OrbitFace R) at triangles
  change Fintype.card G.Dart = 2*Fintype.card G.edgeSet at edges
  change (Fintype.card V : ℤ)-Fintype.card G.edgeSet+Fintype.card (OrbitFace R) = 2 at euler
  rw [Fintype.card_coe]
  omega

include degrees in
theorem frontier (v : ↥s) (w : V) (outside : w ∉ s) (edge : G.Adj v.val w) :
    v ∈ boundary s port := by
  by_contra absent
  have equal := degrees v
  simp only [if_neg absent,add_zero] at equal
  have mapped : ((G.induce (s : Set V)).neighborFinset v).map
      (Function.Embedding.subtype (· ∈ (s : Set V))) = G.neighborFinset v.val ∩ s := by
    ext x
    simp only [Finset.mem_map,Finset.mem_inter]
    constructor
    · rintro ⟨u,adjacent,rfl⟩
      exact ⟨by simpa only [SimpleGraph.mem_neighborFinset,SimpleGraph.induce_adj,
        Function.Embedding.subtype_apply] using adjacent,u.property⟩
    · rintro ⟨adjacent,member⟩
      exact ⟨⟨x,member⟩,by simpa only [SimpleGraph.mem_neighborFinset,SimpleGraph.induce_adj,
        Function.Embedding.subtype_apply] using adjacent,rfl⟩
  have sizes := congrArg Finset.card mapped
  simp only [Finset.card_map,card_neighborFinset_eq_degree] at sizes
  have old := G.card_neighborFinset_eq_degree v.val
  have exactSet : G.neighborFinset v.val ∩ s = G.neighborFinset v.val :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have member : w ∈ G.neighborFinset v.val := by simpa using edge
  have same := Finset.ext_iff.mp exactSet w
  exact outside (Finset.mem_inter.mp (same.mpr member)).2

end
end FourColor.InducedAnnulusBudget
