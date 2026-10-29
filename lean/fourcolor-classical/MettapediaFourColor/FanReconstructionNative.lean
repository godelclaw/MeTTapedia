import MettapediaFourColor.FanMajorityBranch
import MettapediaFourColor.GraphTriangulationEuler
import MettapediaFourColor.HoleBatchTransport

/-!
# Paired-fan reconstruction in two spherical triangulations

The degree-nine consumer switches one free port. The degree-eleven consumer
subdivides an exterior edge and switches one isolated hat. Each initial
exterior fails direct extension for every hub colour. The displayed actual
component switch produces a complete colouring by the uniform path laws.

The exterior may change. These are concrete consumers of the reconstruction
and physical recolouring operations, not universal fan reducibility or
minimal-counterexample exclusions.
-/

namespace FourColor.FanReconstructionNative

open Color SimpleGraph FanDominoRepair PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (walk : List (Fin n)) (ne : walk ≠ []) (chain : walk.IsChain G.Adj)
    (covers : ∀ v, v ∈ walk) : G.Connected := by
  let p := Walk.ofSupport walk ne chain
  have reach (v : Fin n) : G.Reachable (walk.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

namespace Nine

def stars : Fin 17 → List (Fin 17) :=
  ![[1, 10, 16, 9],
    [0, 9, 8, 7, 6, 5, 4, 3, 2, 10],
    [1, 3, 11, 10],
    [1, 4, 11, 2],
    [1, 5, 12, 11, 3],
    [1, 6, 13, 12, 4],
    [1, 7, 14, 13, 5],
    [1, 8, 15, 14, 6],
    [1, 9, 16, 15, 7],
    [0, 16, 8, 1],
    [0, 1, 2, 11, 12, 13, 14, 15, 16],
    [2, 3, 4, 12, 10],
    [4, 5, 13, 10, 11],
    [5, 6, 14, 10, 12],
    [6, 7, 15, 10, 13],
    [7, 8, 16, 10, 14],
    [0, 10, 15, 8, 9]]
def graph : SimpleGraph (Fin 17) where
  Adj u v := v ∈ stars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
def rows : GraphRotationRows.Rows graph := ⟨stars,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : graph.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 17 × Fin 17) := (p.2,rows.next p.2 p.1)
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  have checked : ∀ u, (stars u).all (fun v => decide
      (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def tour : List (Fin 17) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 10, 11, 12, 13, 14, 15, 14, 13,
    12, 11, 10, 16, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem connected : graph.Connected :=
  connected_of_tour graph tour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem darts : Nat.card graph.Dart = 90 := by
  rw [rows.dart_count]
  decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr (by rw [Nat.card_fin,darts])
theorem core_degrees : (stars 10).length = 9 ∧
    ∀ v ∈ ([11, 12, 13, 14, 15, 16] : List (Fin 17)), (stars v).length = 5 := by decide +kernel

def exteriorStars : Fin 10 → List (Fin 10) :=
  ![[1, 9],
    [0, 9, 8, 7, 6, 5, 4, 3, 2],
    [1, 3],
    [1, 4, 2],
    [1, 5, 3],
    [1, 6, 4],
    [1, 7, 5],
    [1, 8, 6],
    [1, 9, 7],
    [0, 8, 1]]
def exterior : SimpleGraph (Fin 10) where
  Adj u v := v ∈ exteriorStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel exterior.Adj := by unfold exterior; infer_instance

def port (i : Fin 10) : Fin 10 := ⟨i.val,by have := i.isLt; omega⟩
def hats (i : Fin 4) : Fin 10 := port (FanMajorityBranch.hat i)
def frees (i : Fin 3) : Fin 10 := port (FanMajorityBranch.free i)
abbrev model := target exterior (0 : Fin 10) 1 2 hats frees

def encode : Vertex (Fin 10) 3 → Fin 17
  | .inl v => (![0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9] : Fin 10 → Fin 17) v
  | .inr none => 10
  | .inr (some (i,false)) => ⟨11 + 2 * i.val,by have := i.isLt; omega⟩
  | .inr (some (i,true)) => ⟨12 + 2 * i.val,by have := i.isLt; omega⟩
def decode : Fin 17 → Vertex (Fin 10) 3 :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr none,
    .inr (some (0,false)), .inr (some (0,true)), .inr (some (1,false)), .inr (some (1,true)),
    .inr (some (2,false)), .inr (some (2,true))]
def iso : model ≃g graph where
  toFun := encode
  invFun := decode
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_rel_iff' := by decide +kernel

def initialValue (v : Fin 10) : Color :=
  if v.val = 0 ∨ v.val = 2 then c2 else if v.val = 1 then c1
  else if v.val < 10 then (if v.val % 2 = 1 then c0 else c3) else c2
def initial : exterior.Coloring Color := .mk initialValue (by decide +kernel)
def preparedValue (v : Fin 10) : Color := if v = 4 then c2 else initialValue v
def prepared : exterior.Coloring Color := .mk preparedValue (by decide +kernel)
theorem isolated_component : ∀ v, exterior.Adj 4 v →
    initial v ≠ c3 ∧ initial v ≠ c2 := by decide +kernel
def component : HoleBatchTransport.Batch initial c3 c2 where
  support := {4}
  active := by decide +kernel
  closed := by decide +kernel
theorem component_switch : component.switch = prepared := by
  ext v
  rw [HoleBatchTransport.Batch.switch_apply]
  by_cases h : v = 4
  · subst v
    simp [component,prepared,preparedValue,initial,initialValue,SimpleGraph.Coloring.mk]
  · simp [component,prepared,preparedValue,initial,h,SimpleGraph.Coloring.mk]

theorem physical : Nonempty (History initial prepared) := by
  rw [← component_switch]
  exact component.physical

theorem no_direct : ¬ ∃ D : model.Coloring Color, ∀ v, D (.inl v) = initial v := by
  rw [PairedFanReconstruction.reconstruct_iff exterior 0 1 2 hats frees (by decide)
    initial c0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem repaired_exists : ∃ D : model.Coloring Color, ∀ v, D (.inl v) = prepared v := by
  apply (PairedFanReconstruction.reconstruct_iff exterior 0 1 2 hats frees (by decide)
    prepared c0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).mpr
  exact Or.inr ⟨0,by decide +kernel⟩
noncomputable def modelFull : model.Coloring Color := Classical.choose repaired_exists
theorem modelFull_exterior (v : Fin 10) : modelFull (.inl v) = prepared v :=
  Classical.choose_spec repaired_exists v

noncomputable def colour : graph.Coloring Color :=
  .mk (fun v => modelFull (iso.symm v))
    (fun edge => modelFull.valid (iso.symm.map_rel_iff.mpr edge))
theorem colour_exterior (v : Fin 10) : colour (encode (.inl v)) = prepared v := by
  change modelFull (iso.symm (iso (.inl v))) = prepared v
  rw [iso.symm_apply_apply]
  exact modelFull_exterior v
theorem reconstructed : Nonempty (graph.Coloring Color) := ⟨colour⟩


def exteriorRows : GraphRotationRows.Rows exterior :=
  ⟨(fun v => (exteriorStars v).reverse),by decide +kernel,
    by intro u v; simp only [List.mem_reverse]; rfl⟩
def exteriorRotation := exteriorRows.rotation (⟨(0,1),by decide +kernel⟩ : exterior.Dart)
theorem exterior_cyclic : exteriorRotation.IsVertexwiseCyclic := exteriorRows.cyclic _
def exteriorTour : List (Fin 10) := [0, 1, 9, 8, 7, 6, 5, 4, 3, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0]
theorem exterior_connected : exterior.Connected :=
  connected_of_tour exterior exteriorTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem exterior_darts : Nat.card exterior.Dart = 34 := by
  rw [exteriorRows.dart_count]
  decide +kernel

theorem boundary_edges : ∀ i : Fin 10, exterior.Adj (port i) (port (i+1)) := by
  decide +kernel
def boundaryDart (i : Fin 10) : exterior.Dart :=
  ⟨(port i,port (i+1)),boundary_edges i⟩
def exteriorRing : List exterior.Dart := List.ofFn boundaryDart
def exteriorRingPairs : List (Fin 10 × Fin 10) :=
  List.ofFn (fun i : Fin 10 => (port i,port (i+1)))
theorem mem_ring (d : exterior.Dart) :
    d ∈ exteriorRing ↔ d.toProd ∈ exteriorRingPairs := by
  have same : exteriorRing.map Dart.toProd = exteriorRingPairs := by
    simp only [exteriorRing,exteriorRingPairs,List.map_ofFn]
    rfl
  rw [← same,List.mem_map]
  exact ⟨fun h => ⟨d,h,rfl⟩,fun ⟨a,ha,h⟩ => Dart.toProd_injective h ▸ ha⟩
def exteriorStep (p : Fin 10 × Fin 10) := (p.2,exteriorRows.next p.2 p.1)
theorem exterior_triangles : ∀ d : exterior.Dart, d ∉ exteriorRing →
    exteriorRotation.toRotationSystem.phi (exteriorRotation.toRotationSystem.phi
      (exteriorRotation.toRotationSystem.phi d)) = d := by
  have checked : ∀ u, (exteriorStars u).all (fun v => decide
      ((u,v) ∉ exteriorRingPairs → exteriorStep (exteriorStep (exteriorStep (u,v))) =
        (u,v))) = true := by decide +kernel
  intro d absent
  apply Dart.ext
  change exteriorStep (exteriorStep (exteriorStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
    ((mem_ring d).not.mp absent)
theorem exterior_boundary : IsCyclicChain
    (fun a b => b = exteriorRotation.toRotationSystem.phi a) exteriorRing := by
  change IsCyclicChain
    (fun a b : exterior.Dart => b = exteriorRotation.vertexRotation a.symm)
    [boundaryDart 0, boundaryDart 1, boundaryDart 2, boundaryDart 3, boundaryDart 4,
    boundaryDart 5, boundaryDart 6, boundaryDart 7, boundaryDart 8, boundaryDart 9]
  rw [isCyclicChain_cons]
  decide +kernel
theorem exterior_distinct : exteriorRing.Nodup := by decide +kernel
theorem exterior_ordered : exteriorRing.map (fun d => d.fst) = List.ofFn port := by
  simp only [exteriorRing,List.map_ofFn]
  rfl
theorem exterior_planar : (SimpleGraphBridge.rotationHypermap exteriorRotation).Planar :=
  GraphDiskEuler.planar exteriorRotation exterior_cyclic exterior_connected
    (GraphTriangulationEuler.covered exterior_connected) exteriorRing (by decide +kernel)
    exterior_boundary exterior_distinct exterior_triangles (by
      rw [Nat.card_fin,exterior_darts]
      decide +kernel)
theorem exterior_closed : KempeClosed
    (KempeBoundarySplit.GraphTrace exterior (List.ofFn port)) := by
  have h := PlanarGraphBoundaryClosure.rotation_closed exteriorRotation exterior_cyclic
    exterior_planar exteriorRing exterior_boundary exterior_distinct exterior_triangles
  rwa [exterior_ordered] at h

/-- Geometry supplies the closure used by the uniform majority repair. -/
theorem majority_consumer : Nonempty (model.Coloring Color) := by
  apply FanMajorityBranch.colourable_of_planar_disk (m := 3) (by decide)
    exterior exteriorRotation exterior_cyclic exterior_planar exteriorRing
    exterior_boundary exterior_distinct exterior_triangles port exterior_ordered initial
  have values : (List.ofFn port).map initial =
      List.ofFn (FanMajorityBranch.boundary (m := 3)) := by decide +kernel
  rw [values,FanMajorityBranch.word_trace]

theorem majority_native : Nonempty (graph.Coloring Color) := by
  obtain ⟨D⟩ := majority_consumer
  exact ⟨.mk (fun v => D (iso.symm v)) (fun edge => D.valid (iso.symm.map_rel_iff.mpr edge))⟩

end Nine

namespace Eleven

def stars : Fin 22 → List (Fin 22) :=
  ![[1, 12, 20, 11],
    [0, 11, 10, 9, 8, 21, 6, 5, 4, 3, 2, 12],
    [1, 3, 13, 12],
    [1, 4, 13, 2],
    [1, 5, 14, 13, 3],
    [1, 6, 15, 14, 4],
    [1, 21, 7, 16, 15, 5],
    [6, 21, 8, 17, 16],
    [1, 9, 18, 17, 7, 21],
    [1, 10, 19, 18, 8],
    [1, 11, 20, 19, 9],
    [0, 20, 10, 1],
    [0, 1, 2, 13, 14, 15, 16, 17, 18, 19, 20],
    [2, 3, 4, 14, 12],
    [4, 5, 15, 12, 13],
    [5, 6, 16, 12, 14],
    [6, 7, 17, 12, 15],
    [7, 8, 18, 12, 16],
    [8, 9, 19, 12, 17],
    [9, 10, 20, 12, 18],
    [0, 12, 19, 10, 11],
    [1, 8, 7, 6]]
def graph : SimpleGraph (Fin 22) where
  Adj u v := v ∈ stars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
def rows : GraphRotationRows.Rows graph := ⟨stars,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : graph.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 22 × Fin 22) := (p.2,rows.next p.2 p.1)
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  have checked : ∀ u, (stars u).all (fun v => decide
      (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by decide +kernel
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
def tour : List (Fin 22) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 12, 13, 14, 15, 16, 17,
    18, 19, 18, 17, 16, 15, 14, 13, 12, 20, 11, 10, 9, 8, 21, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem connected : graph.Connected :=
  connected_of_tour graph tour (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem darts : Nat.card graph.Dart = 120 := by
  rw [rows.dart_count]
  decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr (by rw [Nat.card_fin,darts])
theorem core_degrees : (stars 12).length = 11 ∧
    ∀ v ∈ ([13, 14, 15, 16, 17, 18, 19, 20] : List (Fin 22)),
      (stars v).length = 5 := by decide +kernel

def exteriorStars : Fin 13 → List (Fin 13) :=
  ![[1, 11],
    [0, 11, 10, 9, 8, 12, 6, 5, 4, 3, 2],
    [1, 3],
    [1, 4, 2],
    [1, 5, 3],
    [1, 6, 4],
    [1, 12, 7, 5],
    [6, 12, 8],
    [1, 9, 7, 12],
    [1, 10, 8],
    [1, 11, 9],
    [0, 10, 1],
    [1, 8, 7, 6]]
def exterior : SimpleGraph (Fin 13) where
  Adj u v := v ∈ exteriorStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel exterior.Adj := by unfold exterior; infer_instance

def port (i : Fin 12) : Fin 13 := ⟨i.val,by have := i.isLt; omega⟩
def hats (i : Fin 5) : Fin 13 := port (FanMajorityBranch.hat i)
def frees (i : Fin 4) : Fin 13 := port (FanMajorityBranch.free i)
abbrev model := target exterior (0 : Fin 13) 1 2 hats frees

def encode : Vertex (Fin 13) 4 → Fin 22
  | .inl v => (![0,
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    21] : Fin 13 → Fin 22) v
  | .inr none => 12
  | .inr (some (i,false)) => ⟨13 + 2 * i.val,by have := i.isLt; omega⟩
  | .inr (some (i,true)) => ⟨14 + 2 * i.val,by have := i.isLt; omega⟩
def decode : Fin 22 → Vertex (Fin 13) 4 :=
  ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10,
    .inl 11, .inr none, .inr (some (0,false)), .inr (some (0,true)), .inr (some (1,false)),
    .inr (some (1,true)), .inr (some (2,false)), .inr (some (2,true)), .inr (some (3,false)),
    .inr (some (3,true)), .inl 12]
def iso : model ≃g graph where
  toFun := encode
  invFun := decode
  left_inv := by decide +kernel
  right_inv := by decide +kernel
  map_rel_iff' := by decide +kernel

def initialValue (v : Fin 13) : Color :=
  if v.val = 0 ∨ v.val = 2 then c2 else if v.val = 1 then c1
  else if v.val < 12 then (if v.val % 2 = 1 then c0 else c3) else c2
def initial : exterior.Coloring Color := .mk initialValue (by decide +kernel)
def preparedValue (v : Fin 13) : Color := if v = 7 then c1 else initialValue v
def prepared : exterior.Coloring Color := .mk preparedValue (by decide +kernel)
theorem isolated_component : ∀ v, exterior.Adj 7 v →
    initial v ≠ c0 ∧ initial v ≠ c1 := by decide +kernel
def component : HoleBatchTransport.Batch initial c0 c1 where
  support := {7}
  active := by decide +kernel
  closed := by decide +kernel
theorem component_switch : component.switch = prepared := by
  ext v
  rw [HoleBatchTransport.Batch.switch_apply]
  by_cases h : v = 7
  · subst v
    simp [component,prepared,preparedValue,initial,initialValue,SimpleGraph.Coloring.mk]
  · simp [component,prepared,preparedValue,initial,h,SimpleGraph.Coloring.mk]

theorem physical : Nonempty (History initial prepared) := by
  rw [← component_switch]
  exact component.physical

theorem no_direct : ¬ ∃ D : model.Coloring Color, ∀ v, D (.inl v) = initial v := by
  rw [PairedFanReconstruction.reconstruct_iff exterior 0 1 2 hats frees (by decide)
    initial c0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)]
  decide +kernel

noncomputable def modelFull : model.Coloring Color :=
  FanSingleHatRepair.reconstruct exterior 0 1 2 hats frees prepared 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem modelFull_exterior (v : Fin 13) : modelFull (.inl v) = prepared v := rfl

noncomputable def colour : graph.Coloring Color :=
  .mk (fun v => modelFull (iso.symm v))
    (fun edge => modelFull.valid (iso.symm.map_rel_iff.mpr edge))
theorem colour_exterior (v : Fin 13) : colour (encode (.inl v)) = prepared v := by
  change modelFull (iso.symm (iso (.inl v))) = prepared v
  rw [iso.symm_apply_apply]
  exact modelFull_exterior v
theorem reconstructed : Nonempty (graph.Coloring Color) := ⟨colour⟩


def exteriorRows : GraphRotationRows.Rows exterior :=
  ⟨(fun v => (exteriorStars v).reverse),by decide +kernel,
    by intro u v; simp only [List.mem_reverse]; rfl⟩
def exteriorRotation := exteriorRows.rotation (⟨(0,1),by decide +kernel⟩ : exterior.Dart)
theorem exterior_cyclic : exteriorRotation.IsVertexwiseCyclic := exteriorRows.cyclic _
def exteriorTour : List (Fin 13) := [0, 1, 11, 10, 9, 8, 7, 6, 12, 6, 5, 4, 3, 2, 3, 4, 5, 6,
    7, 8, 9, 10, 11, 1, 0]
theorem exterior_connected : exterior.Connected :=
  connected_of_tour exterior exteriorTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem exterior_darts : Nat.card exterior.Dart = 48 := by
  rw [exteriorRows.dart_count]
  decide +kernel

theorem boundary_edges : ∀ i : Fin 12, exterior.Adj (port i) (port (i+1)) := by
  decide +kernel
def boundaryDart (i : Fin 12) : exterior.Dart :=
  ⟨(port i,port (i+1)),boundary_edges i⟩
def exteriorRing : List exterior.Dart := List.ofFn boundaryDart
def exteriorRingPairs : List (Fin 13 × Fin 13) :=
  List.ofFn (fun i : Fin 12 => (port i,port (i+1)))
theorem mem_ring (d : exterior.Dart) :
    d ∈ exteriorRing ↔ d.toProd ∈ exteriorRingPairs := by
  have same : exteriorRing.map Dart.toProd = exteriorRingPairs := by
    simp only [exteriorRing,exteriorRingPairs,List.map_ofFn]
    rfl
  rw [← same,List.mem_map]
  exact ⟨fun h => ⟨d,h,rfl⟩,fun ⟨a,ha,h⟩ => Dart.toProd_injective h ▸ ha⟩
def exteriorStep (p : Fin 13 × Fin 13) := (p.2,exteriorRows.next p.2 p.1)
theorem exterior_triangles : ∀ d : exterior.Dart, d ∉ exteriorRing →
    exteriorRotation.toRotationSystem.phi (exteriorRotation.toRotationSystem.phi
      (exteriorRotation.toRotationSystem.phi d)) = d := by
  have checked : ∀ u, (exteriorStars u).all (fun v => decide
      ((u,v) ∉ exteriorRingPairs → exteriorStep (exteriorStep (exteriorStep (u,v))) =
        (u,v))) = true := by decide +kernel
  intro d absent
  apply Dart.ext
  change exteriorStep (exteriorStep (exteriorStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)
    ((mem_ring d).not.mp absent)
theorem exterior_boundary : IsCyclicChain
    (fun a b => b = exteriorRotation.toRotationSystem.phi a) exteriorRing := by
  change IsCyclicChain
    (fun a b : exterior.Dart => b = exteriorRotation.vertexRotation a.symm)
    [boundaryDart 0, boundaryDart 1, boundaryDart 2, boundaryDart 3, boundaryDart 4,
    boundaryDart 5, boundaryDart 6, boundaryDart 7, boundaryDart 8, boundaryDart 9,
    boundaryDart 10, boundaryDart 11]
  rw [isCyclicChain_cons]
  decide +kernel
theorem exterior_distinct : exteriorRing.Nodup := by decide +kernel
theorem exterior_ordered : exteriorRing.map (fun d => d.fst) = List.ofFn port := by
  simp only [exteriorRing,List.map_ofFn]
  rfl
theorem exterior_planar : (SimpleGraphBridge.rotationHypermap exteriorRotation).Planar :=
  GraphDiskEuler.planar exteriorRotation exterior_cyclic exterior_connected
    (GraphTriangulationEuler.covered exterior_connected) exteriorRing (by decide +kernel)
    exterior_boundary exterior_distinct exterior_triangles (by
      rw [Nat.card_fin,exterior_darts]
      decide +kernel)
theorem exterior_closed : KempeClosed
    (KempeBoundarySplit.GraphTrace exterior (List.ofFn port)) := by
  have h := PlanarGraphBoundaryClosure.rotation_closed exteriorRotation exterior_cyclic
    exterior_planar exteriorRing exterior_boundary exterior_distinct exterior_triangles
  rwa [exterior_ordered] at h

/-- Geometry supplies the closure used by the uniform majority repair. -/
theorem majority_consumer : Nonempty (model.Coloring Color) := by
  apply FanMajorityBranch.colourable_of_planar_disk (m := 4) (by decide)
    exterior exteriorRotation exterior_cyclic exterior_planar exteriorRing
    exterior_boundary exterior_distinct exterior_triangles port exterior_ordered initial
  have values : (List.ofFn port).map initial =
      List.ofFn (FanMajorityBranch.boundary (m := 4)) := by decide +kernel
  rw [values,FanMajorityBranch.word_trace]

theorem majority_native : Nonempty (graph.Coloring Color) := by
  obtain ⟨D⟩ := majority_consumer
  exact ⟨.mk (fun v => D (iso.symm v)) (fun edge => D.valid (iso.symm.map_rel_iff.mpr edge))⟩

end Eleven

end FourColor.FanReconstructionNative
