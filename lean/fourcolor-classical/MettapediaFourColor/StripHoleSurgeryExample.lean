import MettapediaFourColor.StripTriangleInput
import MettapediaFourColor.StripHighPortExample
import MettapediaFourColor.StripSourceDecision
import Mettapedia.GraphTheory.Kempe.SeparatedChains
import Mathlib.Data.List.Rotate

/-!
# A genuine hole-triangulation input and a three-switch reconstruction

Deleting the last source vertex and adding two diagonals gives a smaller
triangulated sphere. Every colouring of that graph supplies the full
seven-vertex joint relation. One literal input needs a changed sequence
of actual component queries; the displayed three switches reconstruct
the whole original map. This is one contextual consumer, not a uniform
repair selector, internal family or geometric supply theorem.
-/

namespace FourColor.StripHoleSurgeryExample

open SimpleGraph Color TriangleStripAnchors StripResponseSummary StripSourceExtension
open StripPartialColouring
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
set_option maxRecDepth 10000

def ambientStar : Fin 39 → List (Fin 39) := ![[1,38,10,16,17,15],[0,15,2,36,38],[1,15,25,3,36],[2,25,12,24,4,33,36],[3,24,5,34,33],[4,24,28,6,34],[5,28,21,30,7,31,34],[6,30,11,8,31],[7,11,23,9,35,32,31],[8,23,16,10,37,35],[0,38,37,9,16],[7,30,27,23,8],[3,25,22,29,24],[15,17,18,19,26],[18,20,29,22,19],[0,17,13,26,25,2,1],[0,10,9,23,27,17],[0,16,27,21,28,20,18,13,15],[13,17,20,14,19],[13,18,14,22,26],[14,18,17,28,24,29],[6,28,17,27,30],[12,25,26,19,14,29],[8,11,27,16,9],[3,12,29,20,28,5,4],[2,15,26,22,12,3],[13,19,22,25,15],[11,30,21,17,16,23],[5,24,20,17,21,6],[12,22,14,20,24],[6,21,27,11,7],[6,7,8,32,34],[8,35,33,34,31],[3,4,34,32,35,37,36],[4,5,6,31,32,33],[8,9,37,33,32],[1,2,3,33,37,38],[9,10,38,36,33,35],[0,1,36,37,10]]
theorem ambientNodup : ∀ v, (ambientStar v).Nodup := by decide +kernel
theorem ambientSymm : ∀ u v, v ∈ ambientStar u → u ∈ ambientStar v := by decide +kernel
theorem ambientLoopless : ∀ v, v ∉ ambientStar v := by decide +kernel
def ambient : SimpleGraph (Fin 39) where
  Adj u v := v ∈ ambientStar u
  symm := ⟨ambientSymm⟩
  loopless := ⟨ambientLoopless⟩
instance : DecidableRel ambient.Adj := by unfold ambient; infer_instance
def ambientRows : GraphRotationRows.Rows ambient := ⟨ambientStar,ambientNodup,fun _ _ => Iff.rfl⟩
def ambientRotation := ambientRows.rotation (⟨(0,1),by decide +kernel⟩ : ambient.Dart)
theorem ambientCyclic : ambientRotation.IsVertexwiseCyclic := ambientRows.cyclic _
def ambientFaceStep (d : Fin 39 × Fin 39) := (d.2,ambientRows.next d.2 d.1)
theorem ambientFaces : ∀ u, (ambientStar u).all (fun v => decide
    (ambientFaceStep (ambientFaceStep (ambientFaceStep (u,v))) = (u,v))) = true := by decide +kernel
theorem ambientTriangular : ExceptionalOverlap.Triangular ambientRotation := by
  intro d
  apply Dart.ext
  change ambientFaceStep (ambientFaceStep (ambientFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (ambientFaces d.fst) d.snd d.adj)
def ambientTour : List (Fin 39) := [0,1,15,17,16,10,38,36,2,25,26,13,18,20,14,29,12,3,24,28,5,4,34,6,21,27,11,7,30,7,8,23,9,37,33,32,35,32,31,32,33,37,9,23,8,7,11,27,21,6,34,4,5,28,24,3,12,22,19,22,12,29,14,20,18,13,26,25,2,36,38,10,16,17,15,1,0]
theorem ambientChain : ambientTour.IsChain ambient.Adj := by decide +kernel
theorem ambientCovers : ∀ v : Fin 39, v ∈ ambientTour := by decide +kernel
theorem ambientConnected : ambient.Connected := by
  let walk := Walk.ofSupport ambientTour (by decide +kernel) ambientChain
  have reach (v : Fin 39) : ambient.Reachable (ambientTour.head (by decide +kernel)) v := by
    refine ⟨walk.takeUntil v ?_⟩
    simpa only [walk,Walk.support_ofSupport] using ambientCovers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
theorem ambientDarts : Nat.card ambient.Dart = 222 := by
  rw [ambientRows.dart_count]
  decide +kernel
theorem ambientPlanar : (SimpleGraphBridge.rotationHypermap ambientRotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance ambientRotation ambientCyclic ambientConnected
    (GraphTriangulationEuler.covered ambientConnected) ambientTriangular).mpr
      (by rw [Nat.card_fin,ambientDarts])

def smallerStar : Fin 38 → List (Fin 38) := ![[1,36,37,10,16,17,15],[0,15,2,36],[1,15,25,3,36],[2,25,12,24,4,33,36],[3,24,5,34,33],[4,24,28,6,34],[5,28,21,30,7,31,34],[6,30,11,8,31],[7,11,23,9,35,32,31],[8,23,16,10,37,35],[0,37,9,16],[7,30,27,23,8],[3,25,22,29,24],[15,17,18,19,26],[18,20,29,22,19],[0,17,13,26,25,2,1],[0,10,9,23,27,17],[0,16,27,21,28,20,18,13,15],[13,17,20,14,19],[13,18,14,22,26],[14,18,17,28,24,29],[6,28,17,27,30],[12,25,26,19,14,29],[8,11,27,16,9],[3,12,29,20,28,5,4],[2,15,26,22,12,3],[13,19,22,25,15],[11,30,21,17,16,23],[5,24,20,17,21,6],[12,22,14,20,24],[6,21,27,11,7],[6,7,8,32,34],[8,35,33,34,31],[3,4,34,32,35,37,36],[4,5,6,31,32,33],[8,9,37,33,32],[0,1,2,3,33,37],[0,36,33,35,9,10]]
theorem smallerNodup : ∀ v, (smallerStar v).Nodup := by decide +kernel
theorem smallerSymm : ∀ u v, v ∈ smallerStar u → u ∈ smallerStar v := by decide +kernel
theorem smallerLoopless : ∀ v, v ∉ smallerStar v := by decide +kernel
def smaller : SimpleGraph (Fin 38) where
  Adj u v := v ∈ smallerStar u
  symm := ⟨smallerSymm⟩
  loopless := ⟨smallerLoopless⟩
instance : DecidableRel smaller.Adj := by unfold smaller; infer_instance
def smallerRows : GraphRotationRows.Rows smaller := ⟨smallerStar,smallerNodup,fun _ _ => Iff.rfl⟩
def smallerRotation := smallerRows.rotation (⟨(0,1),by decide +kernel⟩ : smaller.Dart)
theorem smallerCyclic : smallerRotation.IsVertexwiseCyclic := smallerRows.cyclic _
def smallerFaceStep (d : Fin 38 × Fin 38) := (d.2,smallerRows.next d.2 d.1)
theorem smallerFaces : ∀ u, (smallerStar u).all (fun v => decide
    (smallerFaceStep (smallerFaceStep (smallerFaceStep (u,v))) = (u,v))) = true := by decide +kernel
theorem smallerTriangular : ExceptionalOverlap.Triangular smallerRotation := by
  intro d
  apply Dart.ext
  change smallerFaceStep (smallerFaceStep (smallerFaceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (smallerFaces d.fst) d.snd d.adj)
def smallerTour : List (Fin 38) := [0,1,15,17,16,10,37,36,2,25,26,13,18,20,14,29,12,3,24,28,5,4,34,6,21,27,11,7,30,7,8,23,9,35,33,32,31,32,33,35,9,23,8,7,11,27,21,6,34,4,5,28,24,3,12,22,19,22,12,29,14,20,18,13,26,25,2,36,37,10,16,17,15,1,0]
theorem smallerChain : smallerTour.IsChain smaller.Adj := by decide +kernel
theorem smallerCovers : ∀ v : Fin 38, v ∈ smallerTour := by decide +kernel
theorem smallerConnected : smaller.Connected := by
  let walk := Walk.ofSupport smallerTour (by decide +kernel) smallerChain
  have reach (v : Fin 38) : smaller.Reachable (smallerTour.head (by decide +kernel)) v := by
    refine ⟨walk.takeUntil v ?_⟩
    simpa only [walk,Walk.support_ofSupport] using smallerCovers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
theorem smallerDarts : Nat.card smaller.Dart = 216 := by
  rw [smallerRows.dart_count]
  decide +kernel
theorem smallerPlanar : (SimpleGraphBridge.rotationHypermap smallerRotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance smallerRotation smallerCyclic smallerConnected
    (GraphTriangulationEuler.covered smallerConnected) smallerTriangular).mpr
      (by rw [Nat.card_fin,smallerDarts])

abbrev sourceVertex := StripHighPortExample.sourceVertex
abbrev source_injective := StripHighPortExample.source_injective
theorem source_edges : ∀ u v, input0099.graph.Adj u v →
    ambient.Adj (sourceVertex u) (sourceVertex v) := by decide +kernel
def sourceHom : input0099.graph →g ambient where
  toFun := sourceVertex
  map_rel' := fun h => source_edges _ _ h

theorem core_stars : ∀ i ∈ StripSpinePreparation.core, ∀ v,
    ambient.Adj (sourceHom i) v →
      ∃ j, input0099.graph.Adj i j ∧ sourceHom j = v := by decide +kernel

/-- The complete prescribed core rotations retain their orientation. -/
theorem source_cyclic : ∀ i : Fin 8,
    List.IsRotated (ambientStar (sourceVertex (vertex0099 i)))
      ((input0099.internalStar (vertex0099 i)).map sourceVertex) := by
  decide +kernel

theorem minimum_degree (v : Fin 39) : 5 ≤ ambient.degree v := by
  have same : ambient.degree v = @SimpleGraph.degree (Fin 39) ambient v (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree (Fin 39) ambient v) (Subsingleton.elim _ _)
  rw [same,ambientRows.degree]
  exact (by decide +kernel : ∀ v : Fin 39, 5 ≤ (ambientStar v).length) v

def deleted : SimpleGraph (Fin 38) where
  Adj u v := ambient.Adj u.castSucc v.castSucc
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩
instance : DecidableRel deleted.Adj := by unfold deleted; infer_instance

theorem smaller_exact : ∀ u v, smaller.Adj u v ↔ deleted.Adj u v ∨
    (u = 0 ∧ (v = 36 ∨ v = 37)) ∨ (v = 0 ∧ (u = 36 ∨ u = 37)) := by
  decide +kernel

/-- Every old face away from the deleted vertex retains its next dart. -/
theorem retained_face_steps : ∀ u v : Fin 38, deleted.Adj u v →
    (ambientFaceStep (u.castSucc,v.castSucc)).2.val < 38 →
      (smallerFaceStep (u,v)).2.val =
        (ambientFaceStep (u.castSucc,v.castSucc)).2.val := by
  decide +kernel

theorem partial_le : deleted ≤ smaller :=
  fun u v h => (smaller_exact u v).mpr (Or.inl h)

theorem strict_vertices : Nat.card (Fin 38) < Nat.card (Fin 39) := by
  simp only [Nat.card_fin]; omega

theorem strict_darts : Nat.card smaller.Dart < Nat.card ambient.Dart := by
  rw [smallerDarts,ambientDarts]; omega

def retainedVertex (v : {v : Fin 19 // Live {7} v}) : Fin 38 :=
  ⟨(sourceVertex v.val).val,by
    have distinct : v.val ≠ 18 := by
      intro equal
      have impossible : ¬ Live {7} (18 : Fin 19) := by
        change ¬ Live {7} (vertex0099 (7 : Fin 8))
        rw [live_core]
        simp
      exact impossible (equal ▸ v.property)
    have checked : ∀ v : Fin 19, v ≠ 18 → (sourceVertex v).val < 38 := by
      decide +kernel
    exact checked v.val distinct⟩

theorem retained_edges : ∀ u v : {v : Fin 19 // Live {7} v},
    StripTriangleInput.Source.Adj u v → smaller.Adj (retainedVertex u) (retainedVertex v) := by
  intro u v edge
  apply partial_le
  change ambient.Adj (retainedVertex u).castSucc (retainedVertex v).castSucc
  have left : (retainedVertex u).castSucc = sourceVertex u.val := Fin.ext rfl
  have right : (retainedVertex v).castSucc = sourceVertex v.val := Fin.ext rfl
  rw [left,right]
  exact source_edges u.val v.val edge

def retainedHom : StripTriangleInput.Source →g smaller where
  toFun := retainedVertex
  map_rel' := fun h => retained_edges _ _ h

/-- Arbitrary smaller-map colourings supply the seven retained vertices. -/
theorem supplied_prefix (D : smaller.Coloring Color) :
    ∃ a d, r4 (StripTriangleInput.boundary smaller retainedHom D) a d :=
  StripTriangleInput.prefix_nonempty smaller retainedHom D

def initialValues : Fin 38 → Color := ![c0,c1,c3,c0,c3,c0,c3,c0,c3,c0,c2,c1,c3,c0,c3,c2,c1,c3,c1,c2,c0,c1,c0,c2,c1,c1,c3,c0,c2,c2,c2,c1,c0,c1,c2,c2,c2,c3]
theorem initial_proper : ∀ u v, smaller.Adj u v → initialValues u ≠ initialValues v := by
  decide +kernel
def inductionColour : smaller.Coloring Color := .mk initialValues (fun h => initial_proper _ _ h)
def state0 : deleted.Coloring Color := inductionColour.restrict partial_le

def chains : Fin 3 → List (Fin 38) := ![[0,10,9,23,27,30,7,30,27,23,9,35,32,34,5,28,20,29,22,19,13,15,13,19,22,29,20,28,5,34,32,35,9,10,0],[2,15,17,28,6,30,6,34,4,3,12,29,14,19,26,19,14,29,12,3,4,34,6,28,17,15,2],[1,2,25,26,25,12,24,4,33,35,33,4,24,12,25,2,1]]
def pairs : Fin 3 → Color × Color := ![(c0,c2),(c0,c3),(c0,c1)]
def updated (i : Fin 3) (C : Fin 38 → Color) (v : Fin 38) : Color :=
  if v ∈ chains i then Equiv.swap (pairs i).1 (pairs i).2 (C v) else C v

def value1 := updated 0 initialValues
def value2 := updated 1 value1
def value3 := updated 2 value2
def values : Fin 3 → Fin 38 → Color := ![initialValues,value1,value2]

theorem chain_checks : ∀ i : Fin 3,
    (chains i).headD 0 ∈ chains i ∧ (chains i).IsChain deleted.Adj ∧
    (∀ x ∈ chains i, values i x = (pairs i).1 ∨ values i x = (pairs i).2) ∧
    (∀ x ∈ chains i, ∀ y, deleted.Adj x y →
      (values i y = (pairs i).1 ∨ values i y = (pairs i).2) → y ∈ chains i) := by
  decide +kernel

def certificate (i : Fin 3) (C : deleted.Coloring Color)
    (same : ∀ v, C v = values i v) :
    KempeSeparatedChains.Certificate C (pairs i).1 (pairs i).2 where
  vertices := chains i
  root := (chains i).headD 0
  root_mem := (chain_checks i).1
  connected := (chain_checks i).2.1
  active := by intro x hx; rw [same]; exact (chain_checks i).2.2.1 x hx
  closed := by
    intro x hx y edge active
    exact (chain_checks i).2.2.2 x hx y edge (by simpa only [same] using active)

noncomputable def first := certificate 0 state0 (fun _ => rfl)
noncomputable def state1 := first.swap
theorem state1_values (v : Fin 38) : state1 v = value1 v := by
  exact first.swap_apply v
noncomputable def second := certificate 1 state1 state1_values
noncomputable def state2 := second.swap
theorem state2_values (v : Fin 38) : state2 v = value2 v := by
  rw [state2,KempeSeparatedChains.Certificate.swap_apply,state1_values]
  rfl
noncomputable def third := certificate 2 state2 state2_values
noncomputable def state3 := third.swap
theorem state3_values (v : Fin 38) : state3 v = value3 v := by
  rw [state3,KempeSeparatedChains.Certificate.swap_apply,state2_values]
  rfl
noncomputable def history : History state0 state3 :=
  .cons first.step (.cons second.step (.cons third.step (.refl _)))
theorem history_length : history.length = 3 := rfl

def exteriorValues (v : Fin 39) : Color :=
  if h : v.val < 38 then value3 ⟨v.val,h⟩ else c0
abbrev Exterior := StripTriangleBlocking.Exterior ambient sourceHom

theorem exterior_proper : ∀ u v, Exterior.Adj u v → exteriorValues u ≠ exteriorValues v := by
  decide +kernel

def endpoint : Exterior.Coloring Color := .mk exteriorValues (fun h => exterior_proper _ _ h)

theorem endpoint_agrees (v : Fin 38) : endpoint v.castSucc = state3 v := by
  rw [state3_values]
  change exteriorValues v.castSucc = value3 v
  simp only [exteriorValues,Fin.val_castSucc,dite_eq_left v.isLt]

def finalCore : Fin 8 → Color := ![c1,c2,c0,c3,c1,c2,c3,c1]
def finalBoundary : Boundary := StripTriangleBlocking.boundary ambient sourceHom endpoint

theorem final_valid : ValidCore finalBoundary finalCore := by
  unfold ValidCore
  decide +kernel

theorem selected : unary finalBoundary 7 (finalCore 7) ∧
    ¬ SimpleGraph.BinaryConstraints.JointTriangle.Blocks (r4 finalBoundary) (finalCore 7) := by
  have prior : ValidExcept finalBoundary {7} finalCore :=
    ⟨fun v _ => final_valid.1 v,fun e he _ _ => final_valid.2 e he⟩
  exact ⟨final_valid.1 7,StripTriangleBlocking.unblocked_of_prefix _ _ prior
    (by decide +kernel) (by decide +kernel)⟩

/-- Three actual current components lead to a whole-map reconstruction. -/
theorem reconstructed : ∃ whole : ambient.Coloring Color,
    ∀ x ∈ StripSpinePreparation.exterior ambient sourceHom, whole x = endpoint x :=
  StripTriangleBlocking.reconstruct ambient sourceHom source_injective core_stars
    endpoint selected.1 selected.2

end FourColor.StripHoleSurgeryExample
