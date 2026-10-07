import MettapediaFourColor.StripSixPhaseExample
import MettapediaFourColor.StripSpinePreparation

/-!
# A surviving high boundary port and an adaptive strip repair

Three exterior flips retain the complete D0099 core stars and its facial
reading, while boundary port eight has degree seven. A literal two-round
repair rereads an actual component after the first switch, then releases
one degree-three corner. This sphere is a test of the residual mechanism,
not a minimal counterexample, a flat-neighbourhood classification, or supply.
-/

namespace FourColor.StripHighPortExample

open Color SimpleGraph StripResponseSummary
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
set_option maxRecDepth 10000

def star : Fin 39 → List (Fin 39) := ![[1,38,10,18,15],[0,15,2,36,38],[1,15,12,29,3,36],[2,29,14,24,4,33,36],[3,24,5,34,33],[4,24,21,6,34],[5,21,30,7,31,34],[6,30,11,8,31],[7,11,23,9,35,32,31],[8,23,10,37,35],[0,38,37,9,23,16,17,18],[7,30,27,16,23,8],[2,15,25,26,22,29],[18,20,19,26,25],[3,29,22,19,20,24],[0,18,25,12,2,1],[10,23,11,27,17],[10,16,27,28,18],[0,10,17,28,20,13,25,15],[13,20,14,22,26],[13,18,28,24,14,19],[5,24,28,30,6],[12,26,19,14,29],[8,11,16,10,9],[3,14,20,28,21,5,4],[12,15,18,13,26],[12,25,13,19,22],[11,30,28,17,16],[17,27,30,21,24,20,18],[2,12,22,14,3],[6,21,28,27,11,7],[6,7,8,32,34],[8,35,33,34,31],[3,4,34,32,35,37,36],[4,5,6,31,32,33],[8,9,37,33,32],[1,2,3,33,37,38],[9,10,38,36,33,35],[0,1,36,37,10]]
theorem row_nodup : ∀ v, (star v).Nodup := by decide +kernel
theorem row_symm : ∀ u v, v ∈ star u → u ∈ star v := by decide +kernel
theorem row_loopless : ∀ v, v ∉ star v := by decide +kernel

def ambient : SimpleGraph (Fin 39) where
  Adj u v := v ∈ star u
  symm := ⟨row_symm⟩
  loopless := ⟨row_loopless⟩
instance : DecidableRel ambient.Adj := by unfold ambient; infer_instance

def rows : GraphRotationRows.Rows ambient := ⟨star,row_nodup,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,(star 0).head!),by decide +kernel⟩ : ambient.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 39 × Fin 39) := (p.2,rows.next p.2 p.1)
theorem face_check : ∀ u, (star u).all (fun v => decide
    (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel

theorem triangular : ExceptionalOverlap.Triangular rotation := by
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (face_check d.fst) d.snd d.adj)

theorem tour_chain : StripSixPhaseExample.tour.IsChain ambient.Adj := by decide +kernel
theorem connected : ambient.Connected := by
  let p := Walk.ofSupport StripSixPhaseExample.tour (by decide +kernel) tour_chain
  have reach (v : Fin 39) : ambient.Reachable (StripSixPhaseExample.tour.head (by decide +kernel)) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using StripSixPhaseExample.tour_covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem dart_count : Nat.card ambient.Dart = 222 := by rw [rows.dart_count]; decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,dart_count])
theorem degree_eq (v : Fin 39) : ambient.degree v = (star v).length := by
  have same : ambient.degree v =
      @SimpleGraph.degree (Fin 39) ambient v (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree (Fin 39) ambient v) (Subsingleton.elim _ _)
  exact same.trans (rows.degree v)
theorem minimum_degree (v : Fin 39) : 5 ≤ ambient.degree v := by
  rw [degree_eq]
  exact (by decide +kernel : ∀ v : Fin 39, 5 ≤ (star v).length) v
theorem port_seven : ambient.degree 8 = 7 := by rw [degree_eq]; decide +kernel

def neighbours : Fin 31 → List (Fin 31) := ![[1,10,15,18],[0,2,15],[1,3,12,15,29],[2,4,14,24,29],[3,5,24],[4,6,21,24],[5,7,21,30],[6,8,11,30],[7,9,11,23],[8,10,23],[0,9,16,17,18,23],[7,8,16,23,27,30],[2,15,22,25,26,29],[18,19,20,25,26],[3,19,20,22,24,29],[0,1,2,12,18,25],[10,11,17,23,27],[10,16,18,27,28],[0,10,13,15,17,20,25,28],[13,14,20,22,26],[13,14,18,19,24,28],[5,6,24,28,30],[12,14,19,26,29],[8,9,10,11,16],[3,4,5,14,20,21,28],[12,13,15,18,26],[12,13,19,22,25],[11,16,17,28,30],[17,18,20,21,24,27,30],[2,3,12,14,22],[6,7,11,21,27,28]]
theorem neighbours_symm : ∀ u v, v ∈ neighbours u → u ∈ neighbours v := by decide +kernel
theorem neighbours_loopless : ∀ v, v ∉ neighbours v := by decide +kernel

def exterior : SimpleGraph (Fin 31) where
  Adj u v := v ∈ neighbours u
  symm := ⟨neighbours_symm⟩
  loopless := ⟨neighbours_loopless⟩
instance : DecidableRel exterior.Adj := by unfold exterior; infer_instance

abbrev includeExterior := StripSixPhaseExample.includeExterior
abbrev port := StripSixPhaseExample.port
abbrev sourceVertex := StripSixPhaseExample.sourceVertex

theorem exterior_adj : ∀ u v, exterior.Adj u v ↔
    ambient.Adj (includeExterior u) (includeExterior v) := by decide +kernel
theorem source_edges : ∀ u v, TriangleStripAnchors.input0099.graph.Adj u v →
    ambient.Adj (sourceVertex u) (sourceVertex v) := by decide +kernel
abbrev source_injective := StripSixPhaseExample.source_injective

def sourceHom : TriangleStripAnchors.input0099.graph →g ambient where
  toFun := sourceVertex
  map_rel' := fun h => source_edges _ _ h

theorem source_covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, ambient.Adj (sourceHom i) v →
    ∃ j, TriangleStripAnchors.input0099.graph.Adj i j ∧ sourceHom j = v := by decide +kernel

theorem core_image (v : Fin 39) :
    v ∈ sourceHom '' (StripSpinePreparation.core : Set (Fin 19)) ↔ 31 ≤ v.val := by
  change (∃ i : Fin 19, i ∈ StripSpinePreparation.core ∧ sourceHom i = v) ↔ _
  exact (by decide +kernel : ∀ v : Fin 39,
    (∃ i : Fin 19, i ∈ StripSpinePreparation.core ∧ sourceHom i = v) ↔ 31 ≤ v.val) v

theorem source_degrees : ∀ i : Fin 19, 11 ≤ i.val →
    ambient.degree (sourceHom i) = (TriangleStripAnchors.input0099.internalStar i).length := by
  intro i hi
  rw [degree_eq]
  revert hi
  fin_cases i <;> decide +kernel

theorem source_faces : ∀ a b c, (a,b,c) ∈ StripSixBarrierGeometry.triangles →
    faceStep (sourceVertex a,sourceVertex b) = (sourceVertex b,sourceVertex c) ∧
    faceStep (sourceVertex b,sourceVertex c) = (sourceVertex c,sourceVertex a) ∧
    faceStep (sourceVertex c,sourceVertex a) = (sourceVertex a,sourceVertex b) := by
  decide +kernel

/-- The two core turns used by the existing low-port alternative survive;
the degree-seven guard is deliberately on its residual side. -/
theorem source_turns : rows.next (sourceVertex 12) (sourceVertex 11) = sourceVertex 8 ∧
    rows.next (sourceVertex 12) (sourceVertex 8) = sourceVertex 15 := by decide +kernel

def values : Fin 4 → Fin 31 → Color
  | 0 => ![c0,c1,c0,c2,c1,c0,c2,c0,c2,c3,c2,c1,c3,c2,c0,c2,c3,c1,c3,c3,c1,c1,c2,c0,c3,c0,c1,c0,c2,c1,c3]
  | 1 => ![c1,c0,c1,c2,c1,c0,c2,c0,c2,c3,c2,c1,c3,c2,c1,c2,c3,c1,c3,c3,c0,c1,c2,c0,c3,c0,c1,c0,c2,c0,c3]
  | 2 => ![c1,c0,c1,c0,c1,c0,c2,c0,c2,c3,c2,c1,c3,c2,c1,c2,c3,c1,c3,c3,c0,c1,c0,c0,c3,c0,c1,c0,c2,c2,c3]
  | 3 => ![c1,c0,c1,c0,c2,c0,c2,c0,c2,c3,c2,c1,c3,c2,c1,c2,c3,c1,c3,c3,c0,c1,c0,c0,c3,c0,c1,c0,c2,c2,c3]
theorem proper : ∀ s u v, exterior.Adj u v → values s u ≠ values s v := by decide +kernel
def state (s : Fin 4) : exterior.Coloring Color := .mk (values s) (fun h => proper s _ _ h)

def firstChain : List (Fin 31) := [0,1,2,29,14,20,14,29,2,1,0]
theorem first_checked : (0 : Fin 31) ∈ firstChain ∧
    firstChain.IsChain exterior.Adj ∧
    (∀ x ∈ firstChain, state 0 x = c0 ∨ state 0 x = c1) ∧
    (∀ x ∈ firstChain, ∀ y, exterior.Adj x y →
      (state 0 y = c0 ∨ state 0 y = c1) → y ∈ firstChain) := by decide +kernel
def first : KempeSeparatedChains.Certificate (state 0) c0 c1 where
  vertices := firstChain
  root := 0
  root_mem := first_checked.1
  connected := first_checked.2.1
  active := first_checked.2.2.1
  closed := first_checked.2.2.2

theorem first_eq : first.swap = state 1 := by
  ext x
  rw [KempeSeparatedChains.Certificate.swap_apply]
  exact (by decide +kernel : ∀ x : Fin 31,
    (if x ∈ firstChain then Equiv.swap c0 c1 (state 0 x) else state 0 x) = state 1 x) x

def rereadChain : List (Fin 31) := [3,29,22,29,3]
theorem reread_checked : (3 : Fin 31) ∈ rereadChain ∧
    rereadChain.IsChain exterior.Adj ∧
    (∀ x ∈ rereadChain, state 1 x = c0 ∨ state 1 x = c2) ∧
    (∀ x ∈ rereadChain, ∀ y, exterior.Adj x y →
      (state 1 y = c0 ∨ state 1 y = c2) → y ∈ rereadChain) := by decide +kernel
def reread : KempeSeparatedChains.Certificate (state 1) c0 c2 where
  vertices := rereadChain
  root := 3
  root_mem := reread_checked.1
  connected := reread_checked.2.1
  active := reread_checked.2.2.1
  closed := reread_checked.2.2.2

theorem reread_eq : reread.swap = state 2 := by
  ext x
  rw [KempeSeparatedChains.Certificate.swap_apply]
  exact (by decide +kernel : ∀ x : Fin 31,
    (if x ∈ rereadChain then Equiv.swap c0 c2 (state 1 x) else state 1 x) = state 2 x) x

def cornerChain : List (Fin 31) := [4]
theorem corner_checked : (4 : Fin 31) ∈ cornerChain ∧
    cornerChain.IsChain exterior.Adj ∧
    (∀ x ∈ cornerChain, state 2 x = c1 ∨ state 2 x = c2) ∧
    (∀ x ∈ cornerChain, ∀ y, exterior.Adj x y →
      (state 2 y = c1 ∨ state 2 y = c2) → y ∈ cornerChain) := by decide +kernel
def corner : KempeSeparatedChains.Certificate (state 2) c1 c2 where
  vertices := cornerChain
  root := 4
  root_mem := corner_checked.1
  connected := corner_checked.2.1
  active := corner_checked.2.2.1
  closed := corner_checked.2.2.2

theorem corner_eq : corner.swap = state 3 := by
  ext x
  rw [KempeSeparatedChains.Certificate.swap_apply]
  exact (by decide +kernel : ∀ x : Fin 31,
    (if x ∈ cornerChain then Equiv.swap c1 c2 (state 2 x) else state 2 x) = state 3 x) x

noncomputable def repair : History (state 0) (state 3) :=
  .cons (by simpa only [first_eq] using first.step)
    (.cons (by simpa only [reread_eq] using reread.step)
      (.cons (by simpa only [corner_eq] using corner.step) (.refl _)))

theorem repair_length : repair.length = 3 := rfl

/-- The second support was not a component in the original input. -/
theorem newly_closed : exterior.Adj 3 2 ∧ state 0 3 = c2 ∧ state 0 2 = c0 ∧
    (2 : Fin 31) ∉ rereadChain ∧ state 1 2 = c1 := by decide +kernel

theorem not_original_component :
    ¬ ∃ K : ((state 0).bicoloredSubgraph c0 c2).ConnectedComponent,
      ∀ v, v ∈ (state 0).kempeComponentSet c0 c2 K ↔ v ∈ rereadChain := by
  rintro ⟨K,reading⟩
  have three := (reading 3).mpr (by decide +kernel)
  have two := (state 0).mem_kempeComponentSet_of_adj three newly_closed.1
    (Or.inl newly_closed.2.2.1)
  exact newly_closed.2.2.2.1 ((reading 2).mp two)

def staleColour (v : Fin 31) : Color :=
  if v ∈ rereadChain then Equiv.swap c0 c2 (state 0 v) else state 0 v

/-- Reusing the second support before updating its interpretation breaks
properness on a literal edge. Its physical interpretation must be reread. -/
theorem stale_invalid : exterior.Adj 3 2 ∧ staleColour 3 = staleColour 2 := by
  decide +kernel

def finalCore : Fin 8 → Color := ![c3,c0,c3,c1,c1,c2,c0,c3]
theorem final_valid : StripSourceExtension.ProperBoundary (fun i => state 3 (port i)) ∧
    ValidCore (fun i => state 3 (port i)) finalCore := by
  constructor
  · decide +kernel
  · unfold ValidCore unary
    decide +kernel

def sourceColour : TriangleStripAnchors.input0099.graph.Coloring Color :=
  StripSourceExtension.colouring _ finalCore final_valid.1 final_valid.2

/-- Compatible patch and exterior witnesses reconstruct every vertex of
this sphere. The construction uses the generic common-boundary gluing law. -/
theorem reconstructed : ∃ K : ambient.Coloring Color,
    ∀ v, K (includeExterior v) = state 3 v := by
  let outside : Fin 39 → Color := fun v => if h : v.val < 31 then state 3 ⟨v.val,h⟩ else c0
  obtain ⟨K,_,agree⟩ := PatchBoundaryGluing.reconstruct sourceHom
    (StripSpinePreparation.core : Set (Fin 19))
    (fun _ _ _ _ h => source_injective h)
    (by
      rintro a ha ⟨i,hi,eq⟩
      have same : i = a := source_injective eq
      subst i
      exact ha hi) source_covers sourceColour outside
    (by
      intro u v hu hv edge
      have bounds : ∀ x : Fin 39, x ∉ sourceHom '' (StripSpinePreparation.core : Set (Fin 19)) → x.val < 31 :=
        fun x hx => Nat.lt_of_not_ge (fun h => hx ((core_image x).mpr h))
      have bu := bounds u hu
      have bv := bounds v hv
      simp only [outside,dite_eq_left bu,dite_eq_left bv]
      exact (state 3).valid ((exterior_adj _ _).mpr edge))
    (by
      intro a ha
      revert ha
      fin_cases a <;> decide +kernel)
  refine ⟨K,fun v => (agree (includeExterior v) ?_).trans ?_⟩
  · rw [core_image]
    exact Nat.not_le.mpr v.isLt
  · change (if h : v.val < 31 then state 3 ⟨v.val,h⟩ else c0) = state 3 v
    simp

end FourColor.StripHighPortExample
