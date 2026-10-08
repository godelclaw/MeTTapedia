import MettapediaFourColor.StripAdjacentReconstruction
import MettapediaFourColor.StripHighPortExample

/-!
# Actual consumers of overlapping pair release

Flipping the exterior edge 3--14 of the high-port sphere retains every
D0099 core star and its facial reading. Two prepared inputs on the actual
three-hole piece consume the same uniform release and reconstruction law.
The source vertex at 34 belongs to both successive components. The second
component is the pair 5,34. These are checked consumers of a conditional
branch; no universal prepared-input selector or coverage gain is asserted.
-/

namespace FourColor.StripAdjacentExample

open Color SimpleGraph TriangleStripAnchors StripResponseSummary
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
set_option maxRecDepth 10000

def star (v : Fin 39) : List (Fin 39) :=
  match v.val with
  | 3 => [2,29,24,4,33,36]
  | 14 => [19,20,24,29,22]
  | 24 => [3,29,14,20,28,21,5,4]
  | 29 => [2,12,22,14,24,3]
  | _ => StripHighPortExample.star v

theorem row_nodup : ∀ v, (star v).Nodup := by decide +kernel
theorem row_symm : ∀ u v, v ∈ star u → u ∈ star v := by decide +kernel
theorem row_loopless : ∀ v, v ∉ star v := by decide +kernel
def ambient : SimpleGraph (Fin 39) where
  Adj u v := v ∈ star u
  symm := ⟨row_symm⟩
  loopless := ⟨row_loopless⟩
instance : DecidableRel ambient.Adj := by unfold ambient; infer_instance

def rows : GraphRotationRows.Rows ambient := ⟨star,row_nodup,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : ambient.Dart)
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
  have reach (v : Fin 39) : ambient.Reachable
      (StripSixPhaseExample.tour.head (by decide +kernel)) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using StripSixPhaseExample.tour_covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
theorem dart_count : Nat.card ambient.Dart = 222 := by rw [rows.dart_count]; decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,dart_count])

abbrev sourceVertex := StripHighPortExample.sourceVertex
abbrev source_injective := StripHighPortExample.source_injective
theorem source_edges : ∀ u v, input0099.graph.Adj u v →
    ambient.Adj (sourceVertex u) (sourceVertex v) := by decide +kernel
def sourceHom : input0099.graph →g ambient where
  toFun := sourceVertex
  map_rel' := fun h => source_edges _ _ h

theorem core_stars : ∀ i, i ∈ StripSpinePreparation.core → ∀ v,
    ambient.Adj (sourceHom i) v →
      ∃ j, input0099.graph.Adj i j ∧ sourceHom j = v := by decide +kernel
theorem source_faces : ∀ a b c, (a,b,c) ∈ StripSixBarrierGeometry.triangles →
    faceStep (sourceVertex a,sourceVertex b) = (sourceVertex b,sourceVertex c) ∧
    faceStep (sourceVertex b,sourceVertex c) = (sourceVertex c,sourceVertex a) ∧
    faceStep (sourceVertex c,sourceVertex a) = (sourceVertex a,sourceVertex b) := by
  decide +kernel

abbrev joint := StripAdjacentReconstruction.Joint ambient sourceHom
abbrev active := StripAdjacentReconstruction.active ambient sourceHom
abbrev ports := StripAdjacentReconstruction.ports ambient sourceHom
def values (s : Bool) : Fin 39 → Color := if s then ![c1,c0,c1,c0,c3,c2,c1,c0,c2,c0,c2,c1,c0,c0,c0,c2,c0,c1,c3,c3,c2,c3,c1,c3,c1,c1,c2,c3,c0,c3,c2,c0,c1,c0,c0,c3,c0,c1,c3] else ![c1,c0,c1,c0,c3,c2,c1,c0,c2,c0,c2,c1,c0,c0,c0,c2,c0,c1,c3,c1,c2,c3,c2,c3,c1,c1,c3,c3,c0,c3,c2,c0,c1,c0,c0,c3,c0,c1,c3]

theorem proper : ∀ s u v, joint.Adj u v → values s u ≠ values s v := by decide +kernel
def state (s : Bool) : joint.Coloring Color := .mk (values s) (fun h => proper s _ _ h)
theorem initial : ∀ s i, state s (ports i) = StripAdjacentReconstruction.before i := by
  decide +kernel

def firstChain (s : Bool) : List (Fin 39) := if s then [34,6,7,11,16,17,28,24,3,2,1,0,1,2,12,22,14,22,12,25,13,25,12,2,3,24,28,17,16,11,7,6,34,32,34] else [34,6,7,11,16,17,28,24,3,2,1,0,1,2,12,25,13,19,14,19,13,25,12,2,3,24,28,17,16,11,7,6,34,32,34]

theorem first_checked : ∀ s, (34 : Fin 39) ∈ firstChain s ∧
    (firstChain s).IsChain joint.Adj ∧
    (∀ x ∈ firstChain s, state s x = c1 ∨ state s x = c0) ∧
    (∀ x ∈ firstChain s, ∀ y, joint.Adj x y →
      (state s y = c1 ∨ state s y = c0) → y ∈ firstChain s) := by decide +kernel

def first (s : Bool) : KempeSeparatedChains.Certificate (state s) c1 c0 where
  vertices := firstChain s
  root := 34
  root_mem := (first_checked s).1
  connected := (first_checked s).2.1
  active := (first_checked s).2.2.1
  closed := (first_checked s).2.2.2

theorem connections (s : Bool) :
    ports 0 ∈ (state s).kempeComponentSet c1 c0 (first s).component ∧
    ports 9 ∉ (state s).kempeComponentSet c1 c0 (first s).component ∧
    sourceHom 14 ∈ (state s).kempeComponentSet c1 c0 (first s).component := by
  simpa only [KempeSeparatedChains.Certificate.component_mem,first] using
    (by decide +kernel : ∀ s, ports 0 ∈ firstChain s ∧ ports 9 ∉ firstChain s ∧
      sourceHom 14 ∈ firstChain s) s

theorem neighbour_check : ∀ v, joint.Adj (ports 5) v →
    v = ports 4 ∨ v = 24 ∨ v = 21 ∨ v = ports 6 ∨ v = sourceHom 14 := by decide +kernel
theorem neighbour_colours : ∀ s, state s 24 = c1 ∧ state s 21 = c3 := by decide +kernel
theorem neighbour_edge : joint.Adj (ports 3) 24 := by decide +kernel

noncomputable def second (s : Bool) :=
  StripAdjacentReconstruction.second ambient sourceHom source_injective (state s) (initial s)
    (first s).component (connections s).1 (connections s).2.2 core_stars 24 21
    neighbour_check (neighbour_colours s).1 (neighbour_colours s).2 neighbour_edge

noncomputable def repair (s : Bool) : History (state s) (second s).swap :=
  StripAdjacentReconstruction.history ambient sourceHom source_injective (state s) (initial s)
    (first s).component (connections s).1 (connections s).2.2 core_stars 24 21
    neighbour_check (neighbour_colours s).1 (neighbour_colours s).2 neighbour_edge

theorem moves_twice (s : Bool) : state s 34 = c0 ∧ (first s).swap 34 = c1 ∧
    (second s).swap 34 = c2 := by
  have middle : (first s).swap 34 = c1 := by
    rw [KempeSeparatedChains.Certificate.swap_apply]
    exact (by decide +kernel : ∀ s,
      (if (34 : Fin 39) ∈ firstChain s then Equiv.swap c1 c0 (state s 34)
        else state s 34) = c1) s
  refine ⟨(by decide +kernel : ∀ s, state s 34 = c0) s,middle,?_⟩
  rw [KempeSeparatedChains.Certificate.swap_apply]
  change (if (34 : Fin 39) ∈ [5,34] then Equiv.swap c1 c2
    ((state s).swapOnKempeComponent c1 c0 (first s).component 34) else _) = c2
  change (if (34 : Fin 39) ∈ [5,34] then Equiv.swap c1 c2 ((first s).swap 34) else _) = c2
  rw [middle]
  simp

theorem reconstructed (s : Bool) : ∃ D : joint.Coloring Color, ∃ h : History (state s) D,
    h.length = 2 ∧ ∃ whole : ambient.Coloring Color,
      (∀ x ∈ StripSpinePreparation.exterior ambient sourceHom, whole x = D x) ∧
      (∀ i : Fin 19, whole (sourceHom i) = StripAdjacentReconstruction.sourceColouring i) ∧
      ∀ old : joint.Coloring Color,
        (∀ x ∈ StripSpinePreparation.exterior ambient sourceHom, old x = state s x) →
        ∃ final : joint.Coloring Color, Nonempty (History old final) ∧
          ∀ x ∈ active, final x = whole x :=
  StripAdjacentReconstruction.whole_repair ambient sourceHom source_injective (state s)
    (initial s) (first s).component (connections s).1 (connections s).2.1 (connections s).2.2
    core_stars 24 21 neighbour_check (neighbour_colours s).1 (neighbour_colours s).2 neighbour_edge

def partialMap := ambient.induce (active : Set (Fin 39))
def actualReading : partialMap →g joint where
  toFun v := v.val
  map_rel' := fun {u v} edge => ⟨u.property,v.property,edge⟩
def ambientReading : partialMap →g ambient where
  toFun v := v.val
  map_rel' := fun edge => edge

theorem active_eq : ∀ v : Fin 39, v ∈ active ↔ v ≠ 31 ∧ v ≠ 33 ∧ v ≠ 36 := by
  decide +kernel

/-- Isolated bookkeeping vertices disappear. The actual partial map
reaches the restriction of one whole colouring, which restores all three
omitted vertices using the same source witness. -/
theorem actual_repair (s : Bool) : ∃ whole : ambient.Coloring Color,
    Nonempty (History ((state s).comp actualReading) (whole.comp ambientReading)) ∧
      ∀ i : Fin 19, whole (sourceHom i) = StripAdjacentReconstruction.sourceColouring i := by
  obtain ⟨_,_,_,whole,_,inside,restore⟩ := reconstructed s
  obtain ⟨final,⟨jointHistory⟩,agree⟩ := restore (state s) (fun _ _ => rfl)
  obtain ⟨actual⟩ := StripJointPrefixTransport.project_history actualReading jointHistory
  have endpoint : final.comp actualReading = whole.comp ambientReading := by
    apply DFunLike.ext
    intro v
    exact agree v.val v.property
  rw [endpoint] at actual
  exact ⟨whole,⟨actual⟩,inside⟩

end FourColor.StripAdjacentExample
