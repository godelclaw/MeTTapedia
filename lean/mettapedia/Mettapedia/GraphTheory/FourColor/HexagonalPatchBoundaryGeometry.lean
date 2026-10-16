import Mettapedia.GraphTheory.FourColor.HexagonalPatchBoundaryObstruction
import Mettapedia.GraphTheory.FourColor.PlanePatchCurvature
import Mettapedia.GraphTheory.OrbitCountSplitting

/-! # The plane geometry of the seven-hexagon boundary obstruction

Both colouring witnesses and the embedding use the same thirty internal
edge endpoints. The rotation has seven simple hexagonal inner faces and a
simple outer face of length eighteen. Its twelve degree-two vertices occur
in the literal port order. Adding the dangling edges gives the cubic stars
of `HexagonalPatchBoundaryObstruction`.
-/

namespace Mettapedia.GraphTheory.FourColor.HexagonalPatchBoundaryGeometry

open _root_.SimpleGraph HexagonalPatchBoundaryObstruction
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Dart := Fin 60

def edgeOf (d : Dart) : Fin 30 := ⟨d.val/2,by omega⟩
def vertOf (d : Dart) : Vertex :=
  if d.val % 2 = 0 then (internalEnds (edgeOf d)).1 else (internalEnds (edgeOf d)).2

def alphaFun : Dart → Dart :=
  ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30,33,32,35,34,37,36,39,38,41,40,43,42,45,44,47,46,49,48,51,50,53,52,55,54,57,56,59,58]

def rhoFun : Dart → Dart :=
  ![2,8,0,10,6,3,4,12,1,14,5,18,7,22,16,26,9,28,20,17,11,30,24,21,13,32,15,34,19,36,23,40,25,44,27,46,38,35,29,48,42,39,31,50,33,43,37,52,41,54,45,58,47,55,56,53,49,59,51,57]

def rhoInv : Dart → Dart :=
  ![2,8,0,5,6,10,4,12,1,16,3,20,7,24,9,26,14,19,11,28,18,23,13,30,22,32,15,34,17,38,21,42,25,44,27,37,29,46,36,41,31,48,40,45,33,50,35,52,39,56,43,58,47,55,49,53,54,59,51,57]

def alpha : Equiv.Perm Dart where
  toFun := alphaFun
  invFun := alphaFun
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def rho : Equiv.Perm Dart where
  toFun := rhoFun
  invFun := rhoInv
  left_inv := by decide +kernel
  right_inv := by decide +kernel

abbrev source : RotationSystem Vertex (Fin 30) where
  D := Dart
  edgeOf := edgeOf
  vertOf := vertOf
  alpha := alpha
  rho := rho
  alpha_involutive := by decide +kernel
  alpha_fixfree := by decide +kernel
  edge_alpha := by decide +kernel
  edge_fiber_two := by decide +kernel
  vert_rho := by decide +kernel
  outer := 0
  no_self_loops := by decide +kernel

def faceLabel : Dart → Fin 8 :=
  ![7,0,0,7,7,1,1,7,7,0,0,1,1,7,7,2,2,0,0,3,3,1,1,4,4,7,7,2,2,3,3,4,4,7,7,2,2,5,5,3,3,6,6,4,4,7,7,5,5,6,6,7,7,5,5,7,7,6,6,7]

def faceRoot : Fin 8 → Dart :=
  ![1,5,15,19,23,37,41,0]

def facePosition : Dart → Fin 18 :=
  ![0,0,1,17,16,0,1,15,1,5,2,5,2,14,2,0,1,4,3,0,1,4,3,0,1,13,3,5,2,5,2,5,2,12,4,4,3,0,1,4,3,0,1,4,3,11,5,5,2,5,2,10,6,4,3,7,8,4,3,9]

theorem faceLabel_phi : ∀ d, faceLabel (source.phi d) = faceLabel d := by decide +kernel
theorem faceRoot_label : ∀ f, faceLabel (faceRoot f) = f := by decide +kernel
theorem face_steps : ∀ d,
    (source.phi ^ (facePosition d).val) (faceRoot (faceLabel d)) = d := by decide +kernel

theorem faceRoot_sameCycle (d : Dart) :
    source.phi.SameCycle (faceRoot (faceLabel d)) d := by
  refine ⟨((facePosition d).val : ℤ),?_⟩
  rw [zpow_natCast]
  exact face_steps d

theorem face_sameCycle_iff (d e : Dart) :
    source.phi.SameCycle d e ↔ faceLabel d = faceLabel e := by
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,faceLabel_phi]
      exact ih
  · intro h
    have hd := faceRoot_sameCycle d
    rw [h] at hd
    exact hd.symm.trans (faceRoot_sameCycle e)

theorem face_count : Fintype.card (OrbitFace source) = 8 := by
  have h := OrbitCountSplitting.orbitCount_eq_card_of_completeInvariant
    faceLabel face_sameCycle_iff (fun f => ⟨faceRoot f,faceRoot_label f⟩)
  simpa [GoertzelV24PermutationOrbitSurgery.orbitCount,OrbitFace,
    Nat.card_eq_fintype_card] using h

noncomputable section

theorem face_darts (d : Dart) : orbitFaceDarts source (dartOrbitFace source d) =
    Finset.univ.filter (fun e => faceLabel e = faceLabel d) := by
  ext e
  rw [mem_orbitFaceDarts_iff]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact Quotient.eq.trans (face_sameCycle_iff e d)

theorem outer_label : faceLabel source.outer = 7 := by decide +kernel

theorem outer_darts : PlanePatchCurvature.outerDarts source =
    Finset.univ.filter (fun d => faceLabel d = 7) := by
  change orbitFaceDarts source (dartOrbitFace source source.outer) = _
  rw [face_darts,outer_label]

theorem face_vertices_injective : ∀ d e : Dart,
    faceLabel d = faceLabel e → vertOf d = vertOf e → d = e := by decide +kernel

theorem all_faces_simple (f : OrbitFace source) :
    Set.InjOn source.vertOf (orbitFaceDarts source f : Set Dart) := by
  intro d hd e he sameVertex
  have sameFace : dartOrbitFace source d = dartOrbitFace source e :=
    (mem_orbitFaceDarts_iff source f d).mp hd |>.trans
      ((mem_orbitFaceDarts_iff source f e).mp he).symm
  exact face_vertices_injective d e ((face_sameCycle_iff d e).mp
    (Quotient.exact sameFace)) sameVertex

theorem vertex_steps : ∀ d e : Dart, vertOf d = vertOf e →
    ∃ i : Fin 3, (rho ^ i.val) d = e := by decide +kernel

theorem rotation_cyclic : VertexRotationCyclic source := by
  intro d e h
  obtain ⟨i,hi⟩ := vertex_steps d e h
  exact ⟨(i.val : ℤ),by rw [zpow_natCast]; exact hi⟩

def primal := rotationPrimalGraph source

instance : DecidableRel primal.Adj := fun u v =>
  inferInstanceAs (Decidable (∃ d : Dart, vertOf d = u ∧ vertOf (alpha d) = v))

def parent : Vertex → Vertex :=
  ![0,3,0,0,1,2,3,4,5,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20]

def depth : Vertex → Nat :=
  ![0,2,1,1,3,2,2,4,3,3,3,5,4,4,4,6,5,5,5,6,6,6,7,7]

theorem parent_adjacent : ∀ v : Vertex, v ≠ 0 → primal.Adj (parent v) v := by
  decide +kernel
theorem parent_decreases : ∀ v : Vertex, v ≠ 0 → depth (parent v) < depth v := by
  decide +kernel

theorem connected : primal.Connected := by
  have reach : ∀ n : Nat, ∀ v : Vertex, depth v = n → primal.Reachable 0 v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases root : v = 0
      · subst v; exact Reachable.refl 0
      · exact (ih (depth (parent v)) (by simpa [← hv] using parent_decreases v root)
          (parent v) rfl).trans (parent_adjacent v root).reachable
  exact ⟨fun u v => (reach _ u rfl).symm.trans (reach _ v rfl)⟩

def boundaryVertices : Finset Vertex :=
  (Finset.univ.filter (fun d : Dart => faceLabel d = 7)).image vertOf

theorem boundary_vertices : PlanePatchCurvature.boundaryVertices source = boundaryVertices := by
  simp only [PlanePatchCurvature.boundaryVertices,outer_darts,boundaryVertices]

theorem patch : PlanePatchCurvature.Patch source where
  connected := connected
  rotationCyclic := rotation_cyclic
  euler := by rw [face_count]; norm_num
  outer_simple := all_faces_simple _
  boundary_degree := by rw [boundary_vertices]; decide +kernel
  interior_degree := by rw [boundary_vertices]; decide +kernel

theorem inner_hexagons : ∀ f ∈ PlanePatchCurvature.innerFaces source,
    (orbitFaceDarts source f).card = 6 := by
  intro f hf
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq source f
  have outside : faceLabel d ≠ 7 := by
    intro eq
    have hface : dartOrbitFace source d = PlanePatchCurvature.outerFace source :=
      Quotient.sound ((face_sameCycle_iff d source.outer).mpr (eq.trans outer_label.symm))
    simp [PlanePatchCurvature.innerFaces,hface] at hf
  rw [face_darts]
  exact (by decide +kernel : ∀ d : Dart, faceLabel d ≠ 7 →
    (Finset.univ.filter (fun e => faceLabel e = faceLabel d)).card = 6) d outside

theorem outer_length : (PlanePatchCurvature.outerDarts source).card = 18 := by
  rw [outer_darts]
  decide +kernel

theorem same_incidence : ∀ e : Fin 30,
    source.endpoints e = incidence (e.castLE (by decide)) := by
  decide +kernel

theorem internal_simple : Function.Injective (fun e : Fin 30 =>
    incidence (e.castLE (by decide))) := by decide +kernel

def outerWalk : Fin 18 → Dart :=
  ![0,8,14,26,34,46,52,55,56,59,51,45,33,25,13,7,4,3]

def portSlot : Fin 12 → Fin 18 :=
  ![0,1,3,4,6,7,9,10,12,13,15,16]

theorem outer_walk_next : ∀ i : Fin 18,
    source.phi (outerWalk i) = outerWalk (i+1) := by decide +kernel
theorem outer_walk_complete :
    Finset.univ.image outerWalk = PlanePatchCurvature.outerDarts source := by
  rw [outer_darts]
  decide +kernel
theorem ports_in_order : ∀ i, source.vertOf (outerWalk (portSlot i)) = portVertex i := by
  decide +kernel
theorem port_slots_increasing : StrictMono portSlot := by decide +kernel
theorem ports_exactly_degree_two : ∀ v : Vertex,
    (source.dartsAt v).card = 2 ↔ ∃ i, portVertex i = v := by decide +kernel

def bipartition : Vertex → Fin 2 :=
  ![0,0,1,1,1,0,0,0,1,1,1,1,0,0,0,0,1,1,1,0,0,0,1,1]

theorem bipartite : ∀ u v, primal.Adj u v → bipartition u ≠ bipartition v := by
  decide +kernel

/-- The obstruction has connected spherical geometry, exclusively hexagonal
inner faces, a simple cofacial ordered boundary, and cubic retained stars.
It does not assume any colouring-selection oracle. -/
theorem plane_hexagonal_counterexample :
    PlanePatchCurvature.Patch source ∧
    (∀ f ∈ PlanePatchCurvature.innerFaces source, (orbitFaceDarts source f).card = 6) ∧
    ∃ C D : Field, C.boundaryWord boundary = D.boundaryWord boundary ∧
      ¬ Relation.ReflTransGen BoundaryFixedStep C D :=
  ⟨patch,inner_hexagons,counterexample⟩

end
end Mettapedia.GraphTheory.FourColor.HexagonalPatchBoundaryGeometry
