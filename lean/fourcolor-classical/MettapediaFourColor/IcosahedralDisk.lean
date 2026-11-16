import MettapediaFourColor.IndexedDiskBoundary
import MettapediaFourColor.TriangularDiskBoundary

/-! # Exact rotation and outer boundary of the icosahedron with one open vertex star -/
namespace FourColor.IcosahedralDisk
open SimpleGraph Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble IndexedTriangularDisk

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

def star : Fin 11 → List (Fin 11) := ![[6,7,8,9,10],[2,6,10,5],[1,3,7,6],[2,4,8,7],[3,5,9,8],[1,10,9,4],[0,10,1,2,7],[0,6,2,3,8],[0,7,3,4,9],[0,8,4,5,10],[0,9,5,1,6]]
def graph : SimpleGraph (Fin 11) := SimpleGraph.fromRel (fun u v => v ∈ star u)
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel (SimpleGraph.fromRel _).Adj)

theorem row_nodup : ∀ v, (star v).Nodup := by decide +kernel
theorem row_adjacent : ∀ u v, v ∈ star u ↔ graph.Adj u v := by decide +kernel
theorem row_nonempty : ∀ v, star v ≠ [] := by decide +kernel
theorem row_minimum : ∀ v, 2 ≤ (star v).length := by decide +kernel

def rows : GraphRotationRows.Rows graph := ⟨star,row_nodup,row_adjacent⟩
def port : Fin 5 → Fin 11 := ![1,5,4,3,2]
theorem boundary_edges : ∀ i : Fin 5, graph.Adj (port i) (port (i-1)) := by decide +kernel
def boundaryDart (i : Fin 5) : graph.Dart := ⟨(port i,port (i-1)),boundary_edges i⟩
def rotation := rows.rotation (boundaryDart 0)
def ring : List graph.Dart := [boundaryDart 0,boundaryDart 4,boundaryDart 3,
  boundaryDart 2,boundaryDart 1]
def ringPairs : List (Fin 11 × Fin 11) := ring.map Dart.toProd

theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _

def tour : List (Fin 11) := [0,6,10,9,8,7,2,1,5,4,3,4,5,1,2,7,8,9,10,6,0]
theorem tour_chain : tour.IsChain graph.Adj := by decide +kernel
theorem tour_covers : ∀ v : Fin 11, v ∈ tour := by decide +kernel

theorem connected : graph.Connected := by
  let walk := Walk.ofSupport tour (by decide +kernel) tour_chain
  have reaches (v : Fin 11) : graph.Reachable (tour.head (by decide +kernel)) v := by
    refine ⟨walk.takeUntil v ?_⟩
    simpa only [walk,Walk.support_ofSupport] using tour_covers v
  exact ⟨fun u v => (reaches u).symm.trans (reaches v)⟩

theorem covered : Function.Surjective (fun d : graph.Dart => d.fst) := by
  intro v
  obtain ⟨w,member⟩ := List.exists_mem_of_ne_nil (star v) (row_nonempty v)
  exact ⟨⟨(v,w),(row_adjacent v w).mp member⟩,rfl⟩

theorem minimum : ∀ v, 2 ≤ graph.degree v := by
  intro v
  rw [rows.degree]
  exact row_minimum v

theorem dart_count : Nat.card graph.Dart = 50 := by
  rw [rows.dart_count]
  decide +kernel

def step (p : Fin 11 × Fin 11) : Fin 11 × Fin 11 := (p.2,rows.next p.2 p.1)
theorem face_check : ∀ u v, graph.Adj u v → (u,v) ∉ ringPairs →
    step (step (step (u,v))) = (u,v) := by decide +kernel

theorem mem_ring_iff (d : graph.Dart) : d ∈ ring ↔ d.toProd ∈ ringPairs := by
  rw [ringPairs,List.mem_map]
  exact ⟨fun h => ⟨d,h,rfl⟩,fun ⟨a,ha,same⟩ => Dart.toProd_injective same ▸ ha⟩

theorem triangles : ∀ d : graph.Dart, d ∉ ring → rotation.toRotationSystem.phi
    (rotation.toRotationSystem.phi (rotation.toRotationSystem.phi d)) = d := by
  intro d absent
  apply Dart.ext
  change step (step (step d.toProd)) = d.toProd
  exact face_check d.fst d.snd d.adj ((mem_ring_iff d).not.mp absent)

theorem boundary : IsCyclicChain (fun a b => b = rotation.toRotationSystem.phi a) ring := by
  change IsCyclicChain (fun a b : graph.Dart => b = rotation.vertexRotation a.symm)
    (boundaryDart 0 :: [boundaryDart 4,boundaryDart 3,boundaryDart 2,boundaryDart 1])
  rw [isCyclicChain_cons]
  decide +kernel

theorem distinct : ring.Nodup := by decide +kernel
theorem source_distinct : ring.Pairwise (fun a b => a.fst ≠ b.fst) := by decide +kernel
theorem ring_nonempty : ring ≠ [] := by decide +kernel
theorem ring_head : ring.headD rotation.outer = rotation.outer := rfl

theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  GraphDiskEuler.planar rotation cyclic connected covered ring ring_nonempty
    boundary distinct triangles (by rw [Nat.card_fin,dart_count]; decide +kernel)

theorem geometry : DiskGeometry rotation.toRotationSystem := {
  connected := by rw [EulerianSimpleColouring.primal]; exact connected
  cyclic := fun a b same => (cyclic a.fst).2 rfl same.symm
  euler := GraphSphericalEuler.balance rotation cyclic connected covered planar
  outer_simple := TriangularDiskBoundary.outer_simple rotation.toRotationSystem ring
    boundary distinct ring_nonempty ring_head source_distinct
  triangles := TriangularDiskBoundary.inner_triangles rotation.toRotationSystem ring
    boundary distinct ring_nonempty ring_head triangles
  minimum := fun v => by rw [EulerianSimpleColouring.degree]; exact minimum v }

theorem boundaryDart_injective : Function.Injective boundaryDart := by decide +kernel
theorem boundaryDart_mem : ∀ i, boundaryDart i ∈ ring := by decide +kernel

def rim : Fin 5 ≃ OuterDart rotation.toRotationSystem :=
  Equiv.ofBijective (fun i => ⟨boundaryDart i,
    (TriangularDiskBoundary.ring_exact rotation.toRotationSystem ring boundary distinct
      ring_nonempty ring_head _).mp (boundaryDart_mem i)⟩) (by
    constructor
    · intro i j same
      exact boundaryDart_injective (congrArg Subtype.val same)
    · intro d
      have member := (TriangularDiskBoundary.ring_exact rotation.toRotationSystem ring
        boundary distinct ring_nonempty ring_head d.val).mpr d.property
      have occurs : ∃ i, boundaryDart i = d.val := by
        simp only [ring,List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with same | same | same | same | same
        · exact ⟨0,same.symm⟩
        · exact ⟨4,same.symm⟩
        · exact ⟨3,same.symm⟩
        · exact ⟨2,same.symm⟩
        · exact ⟨1,same.symm⟩
      obtain ⟨i,same⟩ := occurs
      exact ⟨i,Subtype.ext same⟩)

theorem outer_order : ∀ i : Fin 5,
    rotation.toRotationSystem.phi (boundaryDart (finRotate 5 i)) = boundaryDart i := by
  decide +kernel

def cap : Cap rotation.toRotationSystem (finRotate 5) :=
  ofBoundary rotation.toRotationSystem geometry (finRotate 5) rim outer_order

def backwards : Cap rotation.toRotationSystem (finRotate 5).symm :=
  cap.reindex (finRotate 5).symm Fin.revPerm (by decide +kernel)

end
end FourColor.IcosahedralDisk
