import MettapediaFourColor.FacialContractTransport
import MettapediaFourColor.GraphRotationRows

/-!
# Native fan consumers of contraction transport

Two spherical triangulations contain the leading five-neighbour path of
one-six fans with hub degrees seven and eight. Different exterior caps
retain their actual adjacencies and component histories. Every complete
single-edge contract assignment enters the same path transport theorem.

The displayed sources also fail reconstruction with their entire exterior
fixed. This is a fixed-field obstruction, not a trapped Kempe class. The
transport theorem ends either in a proper colouring or another contract;
no independent finishing law for the latter is asserted.
-/

namespace FourColor.FacialContractTransportNative

open Color SimpleGraph FacialHoleExchange FacialHoleRouting FacialContractTransport
open BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

set_option maxRecDepth 16384

noncomputable section

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (tour : List (Fin n)) (ne : tour ≠ []) (chain : tour.IsChain G.Adj)
    (covers : ∀ v, v ∈ tour) : G.Connected := by
  let p := Walk.ofSupport tour ne chain
  have reach (v : Fin n) : G.Reachable (tour.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

namespace Degree7

def stars : Fin 16 → List (Fin 16) :=
  ![[1,9,13,8,15],
  [0,15,8,14,2,9],
  [1,14,3,10,9],
  [2,14,4,10],
  [3,14,5,11,10],
  [4,14,6,12,11],
  [5,14,7,12],
  [6,14,8,13,12],
  [0,13,7,14,1,15],
  [0,1,2,10,11,12,13],
  [2,3,4,11,9],
  [4,5,12,9,10],
  [5,6,7,13,9,11],
  [0,9,12,7,8],
  [1,8,7,6,5,4,3,2],
  [0,8,1]]
private theorem symmetric : ∀ u v, v ∈ stars u → u ∈ stars v := by decide +kernel
private theorem loopless : ∀ v, v ∉ stars v := by decide +kernel

def graph : SimpleGraph (Fin 16) where
  Adj u v := v ∈ stars u
  symm := ⟨symmetric⟩
  loopless := ⟨loopless⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance

def rows : GraphRotationRows.Rows graph :=
  ⟨stars,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : graph.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 16 × Fin 16) := (p.2,rows.next p.2 p.1)
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  have checked : ∀ u, (stars u).all (fun v => decide
      (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def tour : List (Fin 16) := [0,1,15,8,13,9,2,14,7,6,5,4,3,10,11,12,11,10,3,4,
  5,6,7,14,2,9,13,8,15,1,0]
theorem connected : graph.Connected :=
  connected_of_tour graph tour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem darts : Nat.card graph.Dart = 84 := by
  rw [rows.dart_count]
  decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,darts])
private theorem degree_row (v : Fin 16) : graph.degree v = (stars v).length := by
  rw [← graph.card_neighborSet_eq_degree]
  have h := rows.degree v
  rw [← graph.card_neighborSet_eq_degree] at h
  simpa only [← Nat.card_eq_fintype_card,rows] using h

theorem hub_degree : graph.degree 9 = 7 := by
  rw [degree_row]
  decide +kernel

def path : graph.Walk 11 10 :=
  .cons (v := 10) (by decide +kernel) (.nil)
theorem path_simple : path.IsPath := .mk' (by decide +kernel)
theorem path_degrees : ∀ v ∈ path.support, graph.degree v = 5 := by
  have checked : ∀ v ∈ path.support, (stars v).length = 5 := by decide +kernel
  intro v mem
  rw [degree_row]
  exact checked v mem

def region : Finset (Fin 16) := path.support.toFinset
def outside : Set (Fin 16) := {v | v ∉ region}
instance : DecidablePred (· ∈ outside) := by unfold outside; infer_instance
instance (h p x y : Fin 16) : Decidable (marked h p x y) := by
  unfold marked
  infer_instance
def endpointStar : Star rotation 5 :=
  FacialStripRouting.star rotation cyclic (⟨(10,9),by decide +kernel⟩ : graph.Dart)
    (path_degrees 10 path.end_mem_support)
def peeling : Peeling rotation {10} region 1 :=
  FacialContractTransport.path_peeling cyclic path path_simple path_degrees

theorem source_edge : graph.Adj 9 11 := by decide +kernel
theorem endpoint_edge : graph.Adj 9 10 := by decide +kernel

/-- Every whole contract source enters. The observed exterior includes
all vertices off the displayed path, including the hub and both cap apices. -/
theorem transport (k : Assignment graph (marked 9 11)) :
    Outcome outside (readHole outside (by decide +kernel) (puncture k))
      9 10 (by decide +kernel) := by
  exact through_peeling endpointStar peeling triangular cyclic connected planar
    outside (fun _ mem => fun out => out mem) (by decide +kernel) (puncture k)
    (by decide +kernel)

def sourceValues : Fin 16 → Color := ![c1,c2,c3,c0,c3,c2,c0,c3,c0,c0,c1,c0,c1,c2,c1,c3]
def source : Assignment graph (marked 9 11) :=
  ⟨sourceValues,by decide +kernel⟩
theorem source_transports :
    Outcome outside (readHole outside (by decide +kernel) (puncture source))
      9 10 (by decide +kernel) := transport source

private def patched (f : Fin 2 → Color) (v : Fin 16) : Color :=
  if inside : 10 ≤ v.val ∧ v.val ≤ 11 then
    f ⟨v.val-10,by omega⟩ else sourceValues v
private theorem region_range : ∀ v : Fin 16,
    v ∈ region ↔ 10 ≤ v.val ∧ v.val ≤ 11 := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Check the displayed source against the finitely many path recolourings.
private theorem blocked : ∀ f : Fin 2 → Color,
    ¬ (∀ u v, graph.Adj u v → patched f u ≠ patched f v) := by decide +kernel

/-- This source needs a change beyond independent path recolouring. -/
theorem no_fixed_exterior : ¬ ∃ F : graph.Coloring Color,
    ∀ v : outside, F v.val = sourceValues v.val := by
  rintro ⟨F,same⟩
  let f : Fin 2 → Color := fun i => F ⟨10+i.val,by omega⟩
  have reading : ∀ v, patched f v = F v := by
    intro v
    unfold patched
    split_ifs with inside
    · change F ⟨10+(v.val-10),by omega⟩ = F v
      apply congrArg F
      apply Fin.ext
      change 10+(v.val-10) = v.val
      omega
    · exact (same ⟨v,fun mem => inside ((region_range v).mp mem)⟩).symm
  exact blocked f (by intro u v edge; rw [reading,reading]; exact F.valid edge)

end Degree7

namespace Degree8

def stars : Fin 18 → List (Fin 18) :=
  ![[1,10,15,9,17],
  [0,17,2,10],
  [1,17,3,11,10],
  [2,17,9,16,4,11],
  [3,16,5,12,11],
  [4,16,6,13,12],
  [5,16,7,14,13],
  [6,16,8,14],
  [7,16,9,15,14],
  [0,15,8,16,3,17],
  [0,1,2,11,12,13,14,15],
  [2,3,4,12,10],
  [4,5,13,10,11],
  [5,6,14,10,12],
  [6,7,8,15,10,13],
  [0,10,14,8,9],
  [3,9,8,7,6,5,4],
  [0,9,3,2,1]]
private theorem symmetric : ∀ u v, v ∈ stars u → u ∈ stars v := by decide +kernel
private theorem loopless : ∀ v, v ∉ stars v := by decide +kernel

def graph : SimpleGraph (Fin 18) where
  Adj u v := v ∈ stars u
  symm := ⟨symmetric⟩
  loopless := ⟨loopless⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance

def rows : GraphRotationRows.Rows graph :=
  ⟨stars,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : graph.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 18 × Fin 18) := (p.2,rows.next p.2 p.1)
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  have checked : ∀ u, (stars u).all (fun v => decide
      (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def tour : List (Fin 18) := [0,1,17,9,15,10,2,3,16,8,7,6,5,4,12,13,14,13,12,11,
  12,4,5,6,7,8,16,3,2,10,15,9,17,1,0]
theorem connected : graph.Connected :=
  connected_of_tour graph tour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem darts : Nat.card graph.Dart = 96 := by
  rw [rows.dart_count]
  decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,darts])
private theorem degree_row (v : Fin 18) : graph.degree v = (stars v).length := by
  rw [← graph.card_neighborSet_eq_degree]
  have h := rows.degree v
  rw [← graph.card_neighborSet_eq_degree] at h
  simpa only [← Nat.card_eq_fintype_card,rows] using h

theorem hub_degree : graph.degree 10 = 8 := by
  rw [degree_row]
  decide +kernel

def path : graph.Walk 13 11 :=
  .cons (v := 12) (by decide +kernel) (.cons (v := 11) (by decide +kernel) (.nil))
theorem path_simple : path.IsPath := .mk' (by decide +kernel)
theorem path_degrees : ∀ v ∈ path.support, graph.degree v = 5 := by
  have checked : ∀ v ∈ path.support, (stars v).length = 5 := by decide +kernel
  intro v mem
  rw [degree_row]
  exact checked v mem

def region : Finset (Fin 18) := path.support.toFinset
def outside : Set (Fin 18) := {v | v ∉ region}
instance : DecidablePred (· ∈ outside) := by unfold outside; infer_instance
instance (h p x y : Fin 18) : Decidable (marked h p x y) := by
  unfold marked
  infer_instance
def endpointStar : Star rotation 5 :=
  FacialStripRouting.star rotation cyclic (⟨(11,10),by decide +kernel⟩ : graph.Dart)
    (path_degrees 11 path.end_mem_support)
def peeling : Peeling rotation {11} region 2 :=
  FacialContractTransport.path_peeling cyclic path path_simple path_degrees

theorem source_edge : graph.Adj 10 13 := by decide +kernel
theorem endpoint_edge : graph.Adj 10 11 := by decide +kernel

/-- Every whole contract source enters. The observed exterior includes
all vertices off the displayed path, including the hub and both cap apices. -/
theorem transport (k : Assignment graph (marked 10 13)) :
    Outcome outside (readHole outside (by decide +kernel) (puncture k))
      10 11 (by decide +kernel) := by
  exact through_peeling endpointStar peeling triangular cyclic connected planar
    outside (fun _ mem => fun out => out mem) (by decide +kernel) (puncture k)
    (by decide +kernel)

def sourceValues : Fin 18 → Color := ![c1,c2,c1,c2,c0,c3,c2,c0,c3,c0,c0,c3,c1,c0,c1,c2,c1,c3]
def source : Assignment graph (marked 10 13) :=
  ⟨sourceValues,by decide +kernel⟩
theorem source_transports :
    Outcome outside (readHole outside (by decide +kernel) (puncture source))
      10 11 (by decide +kernel) := transport source

private def patched (f : Fin 3 → Color) (v : Fin 18) : Color :=
  if inside : 11 ≤ v.val ∧ v.val ≤ 13 then
    f ⟨v.val-11,by omega⟩ else sourceValues v
private theorem region_range : ∀ v : Fin 18,
    v ∈ region ↔ 11 ≤ v.val ∧ v.val ≤ 13 := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Check the displayed source against the finitely many path recolourings.
private theorem blocked : ∀ f : Fin 3 → Color,
    ¬ (∀ u v, graph.Adj u v → patched f u ≠ patched f v) := by decide +kernel

/-- This source needs a change beyond independent path recolouring. -/
theorem no_fixed_exterior : ¬ ∃ F : graph.Coloring Color,
    ∀ v : outside, F v.val = sourceValues v.val := by
  rintro ⟨F,same⟩
  let f : Fin 3 → Color := fun i => F ⟨11+i.val,by omega⟩
  have reading : ∀ v, patched f v = F v := by
    intro v
    unfold patched
    split_ifs with inside
    · change F ⟨11+(v.val-11),by omega⟩ = F v
      apply congrArg F
      apply Fin.ext
      change 11+(v.val-11) = v.val
      omega
    · exact (same ⟨v,fun mem => inside ((region_range v).mp mem)⟩).symm
  exact blocked f (by intro u v edge; rw [reading,reading]; exact F.valid edge)

end Degree8

end
end FourColor.FacialContractTransportNative
