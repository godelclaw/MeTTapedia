import Mettapedia.GraphTheory.FourColor.L0WiredCapBoundary
import Mettapedia.GraphTheory.FourColor.PortTangleKempeIsomorphism

/-! # Decomposing the literal path exterior at the face-derived cap

The seven cap vertices and the complement of the eleven-vertex patch
partition the actual exterior of the four-vertex path. The decomposition
retains every ambient dart, including both halves of each of its four
joins. It changes the representation of a field, not its Kempe class.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapDecomposition

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24DeletedRegionRotationSplice
open GoertzelV24ComplementaryShoreBoundaryOrder GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24VertexSideReassembly
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open L0WiredCapTrace
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def capVertex : Fin 7 → Vertex := ![0,1,2,4,5,6,7]
def pathVertex : Fin 4 → Vertex := ![3,8,9,10]
theorem capVertex_injective : Function.Injective capVertex := by decide +kernel
def vertexPartition : (Fin 7 ⊕ Fin 4) ≃ Vertex where
  toFun := Sum.elim capVertex pathVertex
  invFun := ![.inl 0,.inl 1,.inl 2,.inr 0,.inl 3,.inl 4,
    .inl 5,.inl 6,.inr 1,.inr 2,.inr 3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def capSlot : L0WiredCapTangle.D → Slot
  | .inl (e,false) => ![(0,2),(0,1),(0,0),(1,1),(4,2),(5,1),(6,1)] e
  | .inl (e,true) => ![(1,0),(4,1),(7,1),(2,0),(5,0),(6,0),(7,0)] e
  | .inr (.inl p) => ![(4,0),(5,2),(2,1)] p
  | .inr (.inr j) => ![(7,2),(6,2),(2,2),(1,2)] j

theorem capSlot_injective : Function.Injective capSlot := by decide +kernel
theorem capSlot_vertex : ∀ d, (capSlot d).1 = capVertex (L0WiredCapTangle.cap.vert d) := by
  decide +kernel
theorem capSlot_surjective : ∀ (v : Fin 7) (s : Fin 3), ∃ d, capSlot d = (capVertex v,s) := by
  decide +kernel
theorem capSlot_flip : ∀ i : L0WiredCapTangle.Interior,
    diagram.flip (capSlot (.inl i)) = some (capSlot (.inl (L0WiredCapTangle.cap.alpha i))) := by
  decide +kernel
theorem capSlot_seam : ∀ j : Fin 4,
    capSlot (.inr (.inr j)) =
      L0WiredCapPatch.coordinates (.inr (L0WiredCapPhysical.outsideOrder.symm (.inl j))) := by
  decide +kernel

def seriesParts {I J X M Z : Type} :
    (((I ⊕ J) ⊕ (M ⊕ M)) ⊕ (X ⊕ Z)) ≃
      ((I ⊕ (X ⊕ M)) ⊕ (J ⊕ (M ⊕ Z))) where
  toFun
    | .inl (.inl (.inl i)) => .inl (.inl i)
    | .inl (.inl (.inr j)) => .inr (.inl j)
    | .inl (.inr (.inl m)) => .inl (.inr (.inr m))
    | .inl (.inr (.inr m)) => .inr (.inr (.inl m))
    | .inr (.inl x) => .inl (.inr (.inl x))
    | .inr (.inr z) => .inr (.inr (.inr z))
  invFun
    | .inl (.inl i) => .inl (.inl (.inl i))
    | .inr (.inl j) => .inl (.inl (.inr j))
    | .inl (.inr (.inr m)) => .inl (.inr (.inl m))
    | .inr (.inr (.inl m)) => .inl (.inr (.inr m))
    | .inl (.inr (.inl x)) => .inr (.inl x)
    | .inr (.inr (.inr z)) => .inr (.inr z)
  left_inv := by rintro (((i|j)|(m|m))|(x|z)) <;> rfl
  right_inv := by rintro ((i|(x|m))|(j|(m|z))) <;> rfl

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
  (injective : Function.Injective (vertex data root))
  (exposed : ∀ p : PartialCubicDartSeparation.Realization.Unpaired (P := diagram),
    ¬ (realization data root cubic closing).imageSide
      ((realization data root cubic closing).dart p.val).snd)
local instance decompositionEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def pathDeleted : Finset V := Finset.univ.image (fun p => vertex data root (pathVertex p))
abbrev nativeKeep := deletedRegionKeep (pathDeleted data root)
abbrev QKeep := L0WiredCapBoundary.outsideKeep data root
abbrev Q := L0WiredCapBoundary.outside data root cubic closing injective exposed
abbrev model := L0WiredCapPhysical.composite (Q data root cubic closing injective exposed)
abbrev ModelD := (((L0WiredCapTangle.Interior ⊕ InternalDart data.toRotationSystem
  (QKeep data root)) ⊕ (Fin 4 ⊕ Fin 4)) ⊕ (Fin 3 ⊕ Fin 3))

include injective in
omit [Fintype V] [DecidableRel G.Adj] in
theorem cap_native (v : Fin 7) : nativeKeep data root (vertex data root (capVertex v)) := by
  change vertex data root (capVertex v) ∉ pathDeleted data root
  intro h
  obtain ⟨p,_,same⟩ := Finset.mem_image.mp h
  have impossible : ∀ (p : Fin 4) (v : Fin 7), pathVertex p ≠ capVertex v := by decide +kernel
  exact impossible p v (injective same)

omit [Fintype V] [DecidableRel G.Adj] in
theorem path_in_patch (v : Fin 4) :
    vertex data root (pathVertex v) ∈ L0WiredCapPatch.deleted data root := by
  exact Finset.mem_image.mpr ⟨pathVertex v,Finset.mem_univ _,rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem cap_in_patch (v : Fin 7) :
    vertex data root (capVertex v) ∈ L0WiredCapPatch.deleted data root := by
  exact Finset.mem_image.mpr ⟨capVertex v,Finset.mem_univ _,rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem outside_native (v : V) (h : QKeep data root v) : nativeKeep data root v := by
  intro path
  obtain ⟨p,_,same⟩ := Finset.mem_image.mp path
  exact h (same ▸ path_in_patch data root p)

def nativeVertexMap : (Fin 7 ⊕ {v // QKeep data root v}) → {v // nativeKeep data root v}
  | .inl v => ⟨vertex data root (capVertex v),cap_native data root injective v⟩
  | .inr v => ⟨v.val,outside_native data root v.val v.property⟩

def nativeVertices : (Fin 7 ⊕ {v // QKeep data root v}) ≃ {v // nativeKeep data root v} :=
  Equiv.ofBijective (nativeVertexMap data root injective) ⟨by
    have disjoint (v : Fin 7) (w : {v // QKeep data root v}) :
        vertex data root (capVertex v) ≠ w.val := by
      intro same
      apply w.property
      rw [← same]
      exact cap_in_patch data root v
    have rawInjective := (injective.comp capVertex_injective).sumElim
      (@Subtype.val_injective V (QKeep data root)) disjoint
    intro a b same
    apply rawInjective
    have hv := congrArg (fun z : {v // nativeKeep data root v} => z.val) same
    cases a <;> cases b <;>
      simpa only [nativeVertexMap,Sum.elim_inl,Sum.elim_inr,Function.comp_apply] using hv,by
    intro v
    by_cases full : v.val ∈ L0WiredCapPatch.deleted data root
    · obtain ⟨w,_,hw⟩ := Finset.mem_image.mp full
      obtain ⟨p|p,rfl⟩ := vertexPartition.surjective w
      · exact ⟨.inl p,Subtype.ext hw⟩
      · apply False.elim
        apply v.property
        rw [← hw]
        exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
    · exact ⟨.inr ⟨v.val,full⟩,rfl⟩⟩

def qDarts : (InternalDart data.toRotationSystem (QKeep data root) ⊕ (Fin 4 ⊕ Fin 3)) ≃
    RetainedDart data.toRotationSystem (QKeep data root) :=
  (Equiv.sumCongr (Equiv.refl _)
    (L0WiredCapPhysical.outsideOrder.symm.trans
      (L0WiredCapBoundary.ports data root cubic closing injective exposed))).trans
    (retainedDartEquivInternalSumBoundary data.toRotationSystem (QKeep data root)).symm

def ambient (d : ModelD data root) : G.Dart :=
  match seriesParts d with
  | .inl c => dart data root (capSlot c)
  | .inr q => (qDarts data root cubic closing injective exposed q).val

theorem q_port (p : Fin 4 ⊕ Fin 3) :
    (qDarts data root cubic closing injective exposed (.inr p)).val =
      (dart data root (L0WiredCapPatch.coordinates
        (.inr (L0WiredCapPhysical.outsideOrder.symm p)))).symm := by
  exact complementBoundaryAlphaEquiv_symm_val data.toRotationSystem (L0WiredCapPatch.deleted data root)
    ((L0WiredCapPatch.occurrence data root cubic closing injective exposed).boundary
      (L0WiredCapPhysical.outsideOrder.symm p))

include injective in
theorem cap_dart_native (c : L0WiredCapTangle.D) :
    nativeKeep data root (dart data root (capSlot c)).fst := by
  rw [dart_fst,capSlot_vertex]
  exact cap_native data root injective _

theorem ambient_native (d : ModelD data root) :
    nativeKeep data root (ambient data root cubic closing injective exposed d).fst := by
  rcases h : seriesParts d with c|q
  · simp only [ambient,h]
    exact cap_dart_native data root injective c
  · simp only [ambient,h]
    exact outside_native data root _ (qDarts data root cubic closing injective exposed q).property

theorem cap_outside_ne (c : L0WiredCapTangle.D)
    (q : InternalDart data.toRotationSystem (QKeep data root) ⊕ (Fin 4 ⊕ Fin 3)) :
    dart data root (capSlot c) ≠ (qDarts data root cubic closing injective exposed q).val := by
  intro same
  have kept := (qDarts data root cubic closing injective exposed q).property
  change QKeep data root (qDarts data root cubic closing injective exposed q).val.fst at kept
  rw [← same,dart_fst,capSlot_vertex] at kept
  exact kept (cap_in_patch data root _)

def nativeDarts : ModelD data root ≃ RetainedDart data.toRotationSystem (nativeKeep data root) :=
  Equiv.ofBijective
    (fun d => ⟨ambient data root cubic closing injective exposed d,
      ambient_native data root cubic closing injective exposed d⟩) ⟨by
    intro d e h
    have same := congrArg Subtype.val h
    change ambient data root cubic closing injective exposed d =
      ambient data root cubic closing injective exposed e at same
    apply seriesParts.injective
    rcases hd : seriesParts d with c|q <;> rcases he : seriesParts e with f|s
    · apply congrArg Sum.inl
      apply capSlot_injective
      exact (realization data root cubic closing).dart_injective injective
        (by simpa only [ambient,hd,he,L0WiredCapTrace.realization] using same)
    · exact (cap_outside_ne data root cubic closing injective exposed c s
        (by simpa only [ambient,hd,he] using same)).elim
    · exact (cap_outside_ne data root cubic closing injective exposed f q
        (by simpa only [ambient,hd,he] using same.symm)).elim
    · apply congrArg Sum.inr
      apply (qDarts data root cubic closing injective exposed).injective
      exact Subtype.ext (by simpa only [ambient,hd,he] using same),by
    intro d
    by_cases full : d.val.fst ∈ L0WiredCapPatch.deleted data root
    · obtain ⟨v,_,hv⟩ := Finset.mem_image.mp full
      obtain ⟨k|p,rfl⟩ := vertexPartition.surjective v
      · obtain ⟨s,hs⟩ := dart_surjective_at data root cubic (capVertex k) d.val hv.symm
        obtain ⟨c,hc⟩ := capSlot_surjective k s
        refine ⟨seriesParts.symm (.inl c),Subtype.ext ?_⟩
        simpa only [ambient,Equiv.apply_symm_apply,hc] using hs
      · have notPath : d.val.fst ∉ pathDeleted data root := d.property
        apply False.elim
        apply notPath
        rw [← hv]
        exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
    · let q : RetainedDart data.toRotationSystem (QKeep data root) := ⟨d.val,full⟩
      refine ⟨seriesParts.symm (.inr ((qDarts data root cubic closing injective exposed).symm q)),
        Subtype.ext ?_⟩
      simp only [ambient,Equiv.apply_symm_apply,q]⟩

def nativeRoot : RetainedDart data.toRotationSystem (nativeKeep data root) :=
  nativeDarts data root cubic closing injective exposed (.inr (.inl 0))
abbrev native := vertexSidePortTangle data (nativeKeep data root)
  (nativeRoot data root cubic closing injective exposed)

theorem ambient_vertex (d : ModelD data root) :
    nativeVertices data root injective ((model data root cubic closing injective exposed).vert d) =
      vertexSideVertex data.toRotationSystem (nativeKeep data root)
        (nativeDarts data root cubic closing injective exposed d) := by
  apply Subtype.ext
  rcases d with ((i|q)|(j|k))|(x|z)
  · change vertex data root (capVertex (L0WiredCapTangle.cap.vert (.inl i))) =
      (dart data root (capSlot (.inl i))).fst
    rw [dart_fst,capSlot_vertex]
  · rfl
  · change vertex data root (capVertex (L0WiredCapTangle.cap.vert (.inr (.inr j)))) =
      (dart data root (capSlot (.inr (.inr j)))).fst
    rw [dart_fst,capSlot_vertex]
  · rfl
  · change vertex data root (capVertex (L0WiredCapTangle.cap.vert (.inr (.inl x)))) =
      (dart data root (capSlot (.inr (.inl x)))).fst
    rw [dart_fst,capSlot_vertex]
  · rfl

theorem ambient_alpha (i : (L0WiredCapTangle.Interior ⊕ InternalDart data.toRotationSystem
    (QKeep data root)) ⊕ (Fin 4 ⊕ Fin 4)) :
    ambient data root cubic closing injective exposed
      (.inl ((model data root cubic closing injective exposed).alpha i)) =
        (ambient data root cubic closing injective exposed (.inl i)).symm := by
  rcases i with (i|q)|(j|k)
  · exact (dart_flip data root cubic closing _ _ (capSlot_flip i)).symm
  · rfl
  · change (qDarts data root cubic closing injective exposed (.inr (.inl j))).val =
      (dart data root (capSlot (.inr (.inr j)))).symm
    rw [q_port,capSlot_seam]
  · change dart data root (capSlot (.inr (.inr k))) =
      (qDarts data root cubic closing injective exposed (.inr (.inl k))).val.symm
    rw [q_port,capSlot_seam]
    simp

theorem ambient_boundary (p : Fin 3 ⊕ Fin 3) :
    ∃ v : Fin 4, (ambient data root cubic closing injective exposed (.inr p)).snd =
      vertex data root (pathVertex v) := by
  rcases p with x|z
  · have finite : ∀ x : Fin 3,
        diagram.flip (capSlot (.inr (.inl x))) =
          some (![ (3,1),(9,1),(3,0)] x) := by decide +kernel
    have reversed := dart_flip data root cubic closing _ _ (finite x)
    refine ⟨![0,2,0] x,?_⟩
    change (dart data root (capSlot (.inr (.inl x)))).symm.fst = _
    rw [reversed,dart_fst]
    fin_cases x <;> rfl
  · refine ⟨![3,3,1] z,?_⟩
    change (qDarts data root cubic closing injective exposed (.inr (.inr z))).val.snd = _
    rw [q_port]
    change (dart data root _).fst = _
    rw [dart_fst]
    fin_cases z <;> rfl

/-- Every model edge, vertex and port is an actual part of this one native
shore. No isomorphism, current matching or repairable field is an input. -/
def isomorphism : PortTangleKempeIsomorphism.Iso
    (model data root cubic closing injective exposed)
    (native data root cubic closing injective exposed) := by
  apply PortTangleKempeIsomorphism.ofRetainedDarts
    (model data root cubic closing injective exposed) data.toRotationSystem (nativeKeep data root)
    (nativeRoot data root cubic closing injective exposed) (nativeVertices data root injective)
    (nativeDarts data root cubic closing injective exposed)
  · intro i
    change nativeKeep data root (ambient data root cubic closing injective exposed (.inl i)).symm.fst
    rw [← ambient_alpha]
    exact ambient_native data root cubic closing injective exposed _
  · intro p kept
    obtain ⟨v,hv⟩ := ambient_boundary data root cubic closing injective exposed p
    change nativeKeep data root (ambient data root cubic closing injective exposed (.inr p)).snd at kept
    rw [hv] at kept
    exact kept (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  · exact ambient_alpha data root cubic closing injective exposed
  · exact ambient_vertex data root cubic closing injective exposed

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapDecomposition
