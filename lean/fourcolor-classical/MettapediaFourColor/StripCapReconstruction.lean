import MettapediaFourColor.StripCrossCapRepair
import MettapediaFourColor.GraphTraceAlignment
import MettapediaFourColor.PlanarGraphBoundaryClosure

/-!
# Compatible graph witnesses for the variable-cap repairs

The two shared cap laws reconstruct a complete D0099 colouring in the same
Kempe-closed exterior. One global colour translation aligns all eleven ports
together, including repeated exterior ports. A planar triangulated disk
supplies the closure from its actual rotation.

The input boundary class is explicit. These consumers do not prove that
every colouring of a smaller replacement enters that class, that the
replacement preserves the intended map class, or that geometry supplies it.
-/

namespace FourColor.StripCapReconstruction

open Color TriangleStripAnchors StripResponseSummary KempeBoundarySplit

/-- A repair of the joint trace reconstructs witnesses agreeing at every port. -/
theorem compatible {V : Type*} (H : SimpleGraph V) (ports : Fin 11 → V)
    (closed : KempeClosed (GraphTrace H (List.ofFn ports)))
    (b : Boundary) (repair : KempeCoclosure StripSymbolicRepair.Terminal
      (trace (List.ofFn b))) (C : H.Coloring Color)
    (initial : ∀ i, C (ports i) = b i) :
    ∃ D : H.Coloring Color, ∃ k : input0099.graph.Coloring Color,
      ∀ i, k (port i) = D (ports i) := by
  have start : GraphTrace H (List.ofFn ports) (trace (List.ofFn b)) := by
    refine ⟨C, ?_⟩
    simp only [List.map_ofFn, Function.comp_def, initial]
  obtain ⟨et,⟨k,hk⟩,⟨D,hD⟩⟩ := repair _ closed start
  have boundary_eq : input0099.boundary = List.ofFn port := by decide +kernel
  obtain ⟨aligned,ha⟩ := GraphTraceAlignment.align input0099.boundary k
    ((List.ofFn ports).map D) (by rw [boundary_eq]; simp) (hk.symm.trans hD)
  have same : (fun i => aligned (port i)) = (fun i => D (ports i)) :=
    List.ofFn_injective (by simpa only [boundary_eq, List.map_ofFn,
      Function.comp_def] using ha)
  exact ⟨D,aligned,fun i => congrFun same i⟩

theorem pinched_compatible {V : Type*} (H : SimpleGraph V) (ports : Fin 11 → V)
    (closed : KempeClosed (GraphTrace H (List.ofFn ports)))
    (x y z q : Color) (guard : StripPinchedRepair.Guard x y z q)
    (C : H.Coloring Color)
    (initial : ∀ i, C (ports i) = StripPinchedRepair.boundary x y z q i) :
    ∃ D : H.Coloring Color, ∃ k : input0099.graph.Coloring Color,
      ∀ i, k (port i) = D (ports i) :=
  compatible H ports closed _ (StripPinchedRepair.boundary_repair x y z q guard) C initial

/-- All six original related inputs consume the same two cap laws. -/
theorem cross_compatible {V : Type*} (H : SimpleGraph V) (ports : Fin 11 → V)
    (closed : KempeClosed (GraphTrace H (List.ofFn ports)))
    (l : Fin 3) (right : Bool) (C : H.Coloring Color)
    (initial : ∀ i, C (ports i) = StripCrossCapRepair.original l right i) :
    ∃ D : H.Coloring Color, ∃ k : input0099.graph.Coloring Color,
      ∀ i, k (port i) = D (ports i) :=
  compatible H ports closed _ (StripCrossCapRepair.original_repair l right) C initial

open Mettapedia.GraphTheory.FourColor.SimpleGraphDartRotation

/-- Disk geometry discharges closure; the boundary input class stays explicit. -/
theorem cross_disk_compatible {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (rotation : Data H) (cyclic : rotation.IsVertexwiseCyclic)
    (planar : (SimpleGraphBridge.rotationHypermap rotation).Planar)
    (r : List H.Dart)
    (boundary : IsCyclicChain (fun a b => b = rotation.toRotationSystem.phi a) r)
    (distinct : r.Nodup)
    (triangles : ∀ d, d ∉ r → rotation.toRotationSystem.phi
      (rotation.toRotationSystem.phi (rotation.toRotationSystem.phi d)) = d)
    (ports : Fin 11 → V) (ordered : r.map (fun d => d.fst) = List.ofFn ports)
    (l : Fin 3) (right : Bool) (C : H.Coloring Color)
    (initial : ∀ i, C (ports i) = StripCrossCapRepair.original l right i) :
    ∃ D : H.Coloring Color, ∃ k : input0099.graph.Coloring Color,
      ∀ i, k (port i) = D (ports i) := by
  have closed := PlanarGraphBoundaryClosure.rotation_closed rotation cyclic planar
    r boundary distinct triangles
  rw [ordered] at closed
  exact cross_compatible H ports closed l right C initial

end FourColor.StripCapReconstruction
