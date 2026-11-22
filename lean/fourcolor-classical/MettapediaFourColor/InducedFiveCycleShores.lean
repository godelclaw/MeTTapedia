import MettapediaFourColor.ConnectedSeparatorShore
import MettapediaFourColor.CycleFaceShores
import MettapediaFourColor.NativeFaceCorners

/-!
# Actual proper connected shores of an induced pentagon

The five-cycle is recognized in the source graph. Its exact facial cut
supplies two connected induced shores. Every triangular source face has
a vertex outside the five-cycle, so nonempty face sides give exclusive
vertex witnesses and strict vertex descent. No cap geometry,
colouring, or recursive colouring hypothesis is assumed.
-/
namespace FourColor.InducedFiveCycleShores

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

private def model : (cycleGraph 5).Walk 0 0 :=
  .cons (show (cycleGraph 5).Adj 0 1 by decide +kernel)
    (.cons (show (cycleGraph 5).Adj 1 2 by decide +kernel)
      (.cons (show (cycleGraph 5).Adj 2 3 by decide +kernel)
        (.cons (show (cycleGraph 5).Adj 3 4 by decide +kernel)
          (.cons (show (cycleGraph 5).Adj 4 0 by decide +kernel) .nil))))

private theorem model_cycle : model.IsCycle := by
  simp [model,SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def]

private theorem no_triangle : ∀ i j k : Fin 5,
    (cycleGraph 5).Adj i j → (cycleGraph 5).Adj j k →
      (cycleGraph 5).Adj k i → False := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (C : cycleGraph 5 ↪g G)

def walk := model.map C.toHom
def vertices : Finset V := Finset.univ.image C

omit [Fintype V] [DecidableEq V] in
theorem walk_cycle : (walk C).IsCycle := model_cycle.map C.injective

omit [Fintype V] in
theorem rim : CycleFaceShores.rim (walk C) = vertices C := by
  ext v
  simp only [CycleFaceShores.rim,walk,SimpleGraph.Walk.support_map,List.mem_toFinset,
    List.mem_map,vertices,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,_,same⟩
    exact ⟨i,same⟩
  · rintro ⟨i,same⟩
    exact ⟨i,by fin_cases i <;> simp [model],same⟩

omit [Fintype V] in
theorem vertex_connected : (G.induce (vertices C : Set V)).Connected := by
  let f : cycleGraph 5 →g G.induce (vertices C : Set V) := {
    toFun := fun i => ⟨C i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    map_rel' := fun edge => C.map_adj_iff.mpr edge }
  apply (cycleGraph_connected (n := 4)).map f
  intro v
  obtain ⟨i,_,same⟩ := Finset.mem_image.mp v.property
  exact ⟨i,Subtype.ext same⟩

include sphere in
theorem missing_vertex (d : G.Dart) :
    ∃ v ∈ NativeFaceCorners.vertices rotation d, v ∉ vertices C := by
  let R := rotation.toRotationSystem
  have first : (R.phi d).fst = d.snd := R.vert_rho _
  have second : (R.phi (R.phi d)).fst = (R.phi d).snd := R.vert_rho _
  have last : (R.phi (R.phi d)).snd = d.fst := by
    have step : (R.phi (R.phi (R.phi d))).fst = (R.phi (R.phi d)).snd := R.vert_rho _
    rw [EulerianDartGeometry.triangular R (EulerianSphere.ofSimple rotation sphere)] at step
    exact step.symm
  have bc : G.Adj d.snd (R.phi d).snd := first ▸ (R.phi d).adj
  have ca : G.Adj (R.phi d).snd d.fst := by
    have edge := (R.phi (R.phi d)).adj
    rwa [second,last] at edge
  by_contra! all
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (all d.fst (by simp [NativeFaceCorners.vertices]))
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (all d.snd (by simp [NativeFaceCorners.vertices]))
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp
    (all (R.phi d).snd (by
      change (R.phi d).snd ∈ ({d.fst,d.snd,(R.phi d).snd} : Finset V)
      simp))
  apply no_triangle i j k
  · exact C.map_adj_iff.mp (by simpa only [hi,hj] using d.adj)
  · exact C.map_adj_iff.mp (by simpa only [hj,hk] using bc)
  · exact C.map_adj_iff.mp (by simpa only [hk,hi] using ca)

theorem corner_dart (d : G.Dart) (v : V)
    (member : v ∈ NativeFaceCorners.vertices rotation d) :
    ∃ q : G.Dart, q.fst = v ∧
      dartOrbitFace rotation.toRotationSystem q = dartOrbitFace rotation.toRotationSystem d := by
  simp only [NativeFaceCorners.vertices,Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨d,rfl,rfl⟩
  · exact ⟨rotation.toRotationSystem.phi d,rotation.toRotationSystem.vert_rho _,
      dartOrbitFace_phi_eq _ _⟩
  · exact ⟨rotation.toRotationSystem.phi (rotation.toRotationSystem.phi d),
      rotation.toRotationSystem.vert_rho _,by simp only [dartOrbitFace_phi_eq]⟩

variable (side : OrbitFace rotation.toRotationSystem → Prop)
  (separates : ∀ d : G.Dart, d.edge ∈ (walk C).edges ↔
    (side (dartOrbitFace rotation.toRotationSystem d) ∧
      ¬ side (dartOrbitFace rotation.toRotationSystem d.symm)) ∨
    (side (dartOrbitFace rotation.toRotationSystem d.symm) ∧
      ¬ side (dartOrbitFace rotation.toRotationSystem d)))

local notation "left" => CycleFaceShores.left rotation (walk C) side
local notation "right" => CycleFaceShores.right rotation (walk C) side

include sphere separates in
theorem connected : (G.induce (left : Set V)).Connected ∧
    (G.induce (right : Set V)).Connected := by
  apply ConnectedSeparatorShore.connected_both G left right
    (CycleFaceShores.cover rotation sphere _ side)
    (fun u v ul ur vr vl => CycleFaceShores.no_cross rotation sphere _ side separates ul ur vr vl)
    sphere.connected
  rw [CycleFaceShores.intersection rotation sphere _ side separates,rim]
  exact vertex_connected C

include sphere separates in
theorem side_vertex (selected : Nonempty {f // side f}) : ∃ v, v ∈ left ∧ v ∉ right := by
  obtain ⟨f,hf⟩ := selected
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq rotation.toRotationSystem f
  obtain ⟨v,onFace,outside⟩ := missing_vertex rotation sphere C d
  obtain ⟨q,source,sameFace⟩ := corner_dart rotation d v onFace
  have offRim : q.fst ∉ CycleFaceShores.rim (walk C) := by rwa [rim,source]
  have inside : side (dartOrbitFace rotation.toRotationSystem q) := sameFace.symm ▸ hf
  refine ⟨v,source ▸ (CycleFaceShores.left_iff rotation sphere _ side separates q offRim).mpr
    inside,?_⟩
  intro member
  have notInside := (CycleFaceShores.right_iff rotation sphere _ side separates q offRim).mp
    (source.symm ▸ member)
  exact notInside inside

include sphere separates in
theorem proper (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f}) :
    (left).card < Fintype.card V ∧ (right).card < Fintype.card V := by
  obtain ⟨a,al,ar⟩ := side_vertex rotation sphere C side separates selected
  have reverse (d : G.Dart) : d.edge ∈ (walk C).edges ↔
      (¬ side (dartOrbitFace rotation.toRotationSystem d) ∧
        ¬¬ side (dartOrbitFace rotation.toRotationSystem d.symm)) ∨
      (¬ side (dartOrbitFace rotation.toRotationSystem d.symm) ∧
        ¬¬ side (dartOrbitFace rotation.toRotationSystem d)) := by
    rw [separates]
    simp only [not_not,and_comm,or_comm]
  obtain ⟨b,bl,br⟩ := side_vertex rotation sphere C (fun f => ¬ side f) reverse other
  have missing : b ∉ left := by
    simpa only [CycleFaceShores.right,CycleFaceShores.left,not_not] using br
  constructor
  all_goals rw [← Finset.card_univ]
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun same => missing (same.symm ▸ Finset.mem_univ b)⟩)
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun same => ar (same.symm ▸ Finset.mem_univ a)⟩)

end
end FourColor.InducedFiveCycleShores
