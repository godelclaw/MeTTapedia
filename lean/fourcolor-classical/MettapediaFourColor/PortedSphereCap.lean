import MettapediaFourColor.PortedSphereOpenGeometry
import Mathlib.Data.Fintype.EquivFin

/-!
# A reusable cap constructor from a five-disk mesh

Exposing the root hole produces another certified annular cap. Its
vertices are the original mesh and five inserted disks, reindexed by an
equivalence. The construction is geometric and can therefore be iterated
without a colouring or reduction-history premise.
-/

namespace FourColor.PortedSphereCap

open SimpleGraph AnnularCapData PortedSphereData
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable (M : PortedSphereData.Certified) (T : Fin 5 → AnnularCapData.Certified) (turn : Column)

abbrev OpenVertex := PortedSphereOpen.Vertex M T
abbrev OpenHalf := PortedSphereOpen.HalfVertex M T
def index : OpenVertex M T ≃ Fin (Fintype.card (OpenVertex M T)) := Fintype.equivFin _
def halfIndex : OpenHalf M T ≃ (Fin (Fintype.card (OpenVertex M T)) ⊕ Column) :=
  Equiv.sumCongr (index M T) (Equiv.refl _)

def raw : AnnularCapData.Raw where
  size := Fintype.card (OpenVertex M T)
  graph := (PortedSphereOpen.graph M T).comap (index M T).symm
  adjacencyDecidable := fun _ _ => inferInstance
  attach := fun side v c => PortedSphereOpen.attach M T turn side ((index M T).symm v) c
  attachDecidable := fun _ _ _ => inferInstance
  template := fun side v =>
    (PortedSphereOpen.template M T turn side ((index M T).symm v)).map (halfIndex M T)
  boundary := fun side c => ((index M T) (PortedSphereOpen.boundary M T turn side c).1,
    (index M T) (PortedSphereOpen.boundary M T turn side c).2)
  gate := (index M T) (PortedSphereOpen.gate M T turn)
  parent := fun v => (index M T) (RootedGraphTree.parent (PortedSphereOpen.graph M T)
    (PortedSphereOpen.connected M T) (PortedSphereOpen.gate M T turn) ((index M T).symm v))
  rank := fun v => (PortedSphereOpen.graph M T).dist ((index M T).symm v)
    (PortedSphereOpen.gate M T turn)

theorem half_admitted (side : Bool) (u v : OpenHalf M T) :
    AnnularCapData.halfAdmitted (raw M T turn) side (halfIndex M T u) (halfIndex M T v) ↔
      PortedSphereOpen.halfAdmitted M T turn side u v := by
  rcases u with u | c
  all_goals rcases v with v | d
  all_goals simp [AnnularCapData.halfAdmitted,raw,halfIndex,
    PortedSphereOpen.halfAdmitted,Equiv.sumCongr_apply]

theorem next_commutes (side : Bool) (u v : OpenHalf M T)
    (admitted : PortedSphereOpen.halfAdmitted M T turn side v u) :
    AnnularCapData.halfNext (raw M T turn) side (halfIndex M T u) (halfIndex M T v) =
      halfIndex M T (PortedSphereOpen.halfNext M T turn side u v) := by
  rcases u with u | c
  · have member : v ∈ PortedSphereOpen.template M T turn side u := by
      rcases v with v | d
      · exact (PortedSphereOpen.template_caps M T turn side u v).mpr admitted.symm
      · exact (PortedSphereOpen.template_row M T turn side u d).mpr admitted
    simpa only [halfIndex,Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,
      AnnularCapData.halfNext,raw,Equiv.symm_apply_apply,PortedSphereOpen.halfNext] using
      ListRotationTransport.next_map (halfIndex M T) (halfIndex M T).injective _
        (PortedSphereOpen.template_nodup M T turn side u) v member
  · rcases v with v | d
    · simp [halfIndex,AnnularCapData.halfNext,raw,PortedSphereOpen.halfNext,
        (index M T).injective.eq_iff]
      split_ifs <;> rfl
    · rfl

def halfPair (e : OpenHalf M T × OpenHalf M T) :
    AnnularCapData.HalfVertex (raw M T turn) × AnnularCapData.HalfVertex (raw M T turn) :=
  (halfIndex M T e.1,halfIndex M T e.2)

theorem face_commutes (side : Bool) (e : OpenHalf M T × OpenHalf M T)
    (admitted : PortedSphereOpen.halfAdmitted M T turn side e.1 e.2) :
    AnnularCapData.halfFace (raw M T turn) side (halfPair M T turn e) =
      halfPair M T turn (PortedSphereOpen.halfFace M T turn side e) :=
  Prod.ext rfl (next_commutes M T turn side e.2 e.1 admitted)

def certified : AnnularCapData.Certified where
  toRaw := raw M T turn
  templateNodup := fun side v =>
    (PortedSphereOpen.template_nodup M T turn side ((index M T).symm v)).map (halfIndex M T).injective
  templateCaps := by
    intro side u v
    change (Sum.inl v : Fin (Fintype.card (OpenVertex M T)) ⊕ Column) ∈
      (PortedSphereOpen.template M T turn side ((index M T).symm u)).map (halfIndex M T) ↔ _
    have named : halfIndex M T (.inl ((index M T).symm v)) = .inl v := by simp [halfIndex]
    rw [← named,List.mem_map_of_injective (halfIndex M T).injective]
    exact PortedSphereOpen.template_caps M T turn side _ _
  templateRow := by
    intro side u c
    change (Sum.inr c : Fin (Fintype.card (OpenVertex M T)) ⊕ Column) ∈
      (PortedSphereOpen.template M T turn side ((index M T).symm u)).map (halfIndex M T) ↔ _
    rw [← show halfIndex M T (.inr c) = .inr c from rfl,
      List.mem_map_of_injective (halfIndex M T).injective]
    exact PortedSphereOpen.template_row M T turn side _ _
  boundaryDistinct := fun side c same => PortedSphereOpen.boundary_distinct M T turn side c
    ((index M T).injective same)
  boundaryAdjacent := by
    intro side v c
    have equality (x : OpenVertex M T) : v = index M T x ↔ (index M T).symm v = x := by
      constructor
      · intro same; rw [same,Equiv.symm_apply_apply]
      · intro same; rw [← (index M T).apply_symm_apply v,same]
    change (v = index M T _ ∨ v = index M T _) ↔ _
    simp only [equality]
    exact PortedSphereOpen.boundary_adjacent M T turn side _ c
  halfClosed := by
    intro side u v admitted
    obtain ⟨u,rfl⟩ := (halfIndex M T).surjective u
    obtain ⟨v,rfl⟩ := (halfIndex M T).surjective v
    have source := (half_admitted M T turn side u v).mp admitted
    change AnnularCapData.halfAdmitted _ side
      (AnnularCapData.halfFace _ side (halfPair M T turn (u,v))).1
      (AnnularCapData.halfFace _ side (halfPair M T turn (u,v))).2
    rw [face_commutes M T turn side (u,v) source]
    exact (half_admitted M T turn side _ _).mpr (PortedSphereOpen.half_closed M T turn side u v source)
  halfTriangles := by
    intro side u v admitted
    obtain ⟨u,rfl⟩ := (halfIndex M T).surjective u
    obtain ⟨v,rfl⟩ := (halfIndex M T).surjective v
    have source := (half_admitted M T turn side u v).mp admitted
    have first := PortedSphereOpen.half_closed M T turn side u v source
    have second := PortedSphereOpen.half_closed M T turn side _ _ first
    change AnnularCapData.halfFace _ side (AnnularCapData.halfFace _ side
      (AnnularCapData.halfFace _ side (halfPair M T turn (u,v)))) = halfPair M T turn (u,v)
    rw [face_commutes M T turn side (u,v) source,
      face_commutes M T turn side _ first,face_commutes M T turn side _ second]
    exact congrArg (halfPair M T turn) (PortedSphereOpen.half_triangles M T turn side u v source)
  tree := by
    intro v different
    have distinct : (index M T).symm v ≠ PortedSphereOpen.gate M T turn := by
      intro same
      exact different (by simpa only [raw,← same,Equiv.apply_symm_apply])
    simpa only [raw,SimpleGraph.comap_adj,Equiv.symm_apply_apply] using
      RootedGraphTree.descending (PortedSphereOpen.graph M T) (PortedSphereOpen.connected M T)
        (PortedSphereOpen.gate M T turn) ((index M T).symm v) distinct
  gateAttached := by
    intro side
    simpa only [raw,Equiv.symm_apply_apply] using PortedSphereOpen.gate_attached M T turn side
  lengthBalance := by
    intro side
    change (∑ v, ((PortedSphereOpen.template M T turn side ((index M T).symm v)).map _).length)+6 = _
    simp only [List.length_map]
    have same := Fintype.sum_equiv (index M T).symm
      (fun v => (PortedSphereOpen.template M T turn side ((index M T).symm v)).length)
      (fun u => (PortedSphereOpen.template M T turn side u).length) (fun _ => rfl)
    rw [same]
    exact PortedSphereOpen.length_balance M T turn side

theorem size : (certified M T turn).size = M.size+∑ p, (T p).size :=
  PortedSphereOpen.vertex_count M T

end
end FourColor.PortedSphereCap
