import MettapediaFourColor.StripAlternatingEntry
import MettapediaFourColor.StripCapReconstruction
import MettapediaFourColor.PatchBoundaryGluing

/-!
# Reconstructing a surrounding graph from alternating-cap repairs

The repaired source and the same exterior agree at all eleven ports.
Complete source stars then glue those witnesses into a colouring of the
whole graph. The exterior has strictly fewer vertices. Boundary labels
may repeat, while interior labels remain distinct and uncaptured.

The admitted initial boundary remains an explicit hypothesis. Neither
automatic input supply nor independent geometric occurrence is assumed
to follow from this reconstruction theorem.
-/

namespace FourColor.StripAlternatingReconstruction

open Color SimpleGraph KempeBoundarySplit TriangleStripAnchors StripResponseSummary

theorem compatible {W : Type*} (H : SimpleGraph W) (ports : Fin 11 → W)
    (closed : KempeClosed (GraphTrace H (List.ofFn ports)))
    (l : Fin 3) (C : H.Coloring Color)
    (initial : ∀ i, C (ports i) = StripAlternatingEntry.original l i) :
    ∃ D : H.Coloring Color, ∃ k : input0099.graph.Coloring Color,
      ∀ i, k (port i) = D (ports i) :=
  StripCapReconstruction.compatible H ports closed _
    (StripAlternatingEntry.original_repair l) C initial

/-- A supplied exact occurrence reconstructs the whole graph and preserves
the complete repaired exterior, including shared boundary vertices. -/
theorem whole_repair {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : input0099.graph →g G)
    (injective : Set.InjOn f {i : Fin 19 | 11 ≤ i.val})
    (no_capture : ∀ a : Fin 19, ¬11 ≤ a.val → f a ∉ f '' {i : Fin 19 | 11 ≤ i.val})
    (e : H ↪g G)
    (outside : ∀ w, e w ∉ f '' {i : Fin 19 | 11 ≤ i.val})
    (covers : ∀ v, v ∉ f '' {i : Fin 19 | 11 ≤ i.val} → ∃ w, e w = v)
    (stars : ∀ i : Fin 19, 11 ≤ i.val → ∀ v, G.Adj (f i) v →
      ∃ j, input0099.graph.Adj i j ∧ f j = v)
    (ports : Fin 11 → W) (boundary : ∀ i, e (ports i) = f (port i))
    (closed : KempeClosed (GraphTrace H (List.ofFn ports)))
    (l : Fin 3) (C : H.Coloring Color)
    (initial : ∀ i, C (ports i) = StripAlternatingEntry.original l i) :
    Fintype.card W < Fintype.card V ∧
      ∃ D : H.Coloring Color, ∃ K : G.Coloring Color, ∀ w, K (e w) = D w := by
  classical
  obtain ⟨D,k,agree⟩ := compatible H ports closed l C initial
  let interior : Set (Fin 19) := {i | 11 ≤ i.val}
  let assignment (v : V) : Color := if h : v ∉ f '' interior then D (covers v h).choose else c0
  have read (w : W) : assignment (e w) = D w := by
    dsimp only [assignment]
    rw [dite_eq_left (outside w)]
    exact congrArg D (e.injective (covers _ (outside w)).choose_spec)
  have valid {v w} (hv : v ∉ f '' interior) (hw : w ∉ f '' interior)
      (edge : G.Adj v w) : assignment v ≠ assignment w := by
    obtain ⟨a,rfl⟩ := covers v hv
    obtain ⟨b,rfl⟩ := covers w hw
    rw [read,read]
    exact D.valid (e.map_adj_iff.mp edge)
  have agreement (a) (ha : a ∉ interior) : k a = assignment (f a) := by
    have h : a.val < 11 := by change ¬11 ≤ a.val at ha; omega
    let i : Fin 11 := ⟨a.val,h⟩
    have same : port i = a := Fin.ext rfl
    rw [← same, ← boundary, read]
    exact agree i
  obtain ⟨K,_,hK⟩ := PatchBoundaryGluing.reconstruct f interior injective
    no_capture stars k assignment valid agreement
  refine ⟨?_,D,K,fun w => (hK _ (outside w)).trans (read w)⟩
  apply Fintype.card_lt_of_injective_of_notMem e e.injective (b := f 11)
  rintro ⟨w,hw⟩
  exact outside w ⟨11,by decide,hw.symm⟩

open Mettapedia.GraphTheory.FourColor.SimpleGraphDartRotation

/-- Actual planar disk geometry supplies the exterior's Kempe closure.
The initial boundary and occurrence hypotheses remain explicit. -/
theorem disk_compatible {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (rotation : Data H) (cyclic : rotation.IsVertexwiseCyclic)
    (planar : (SimpleGraphBridge.rotationHypermap rotation).Planar)
    (r : List H.Dart)
    (boundary : IsCyclicChain (fun a b => b = rotation.toRotationSystem.phi a) r)
    (distinct : r.Nodup)
    (triangles : ∀ d, d ∉ r → rotation.toRotationSystem.phi
      (rotation.toRotationSystem.phi (rotation.toRotationSystem.phi d)) = d)
    (ports : Fin 11 → W) (ordered : r.map (fun d => d.fst) = List.ofFn ports)
    (l : Fin 3) (C : H.Coloring Color)
    (initial : ∀ i, C (ports i) = StripAlternatingEntry.original l i) :
    ∃ D : H.Coloring Color, ∃ k : input0099.graph.Coloring Color,
      ∀ i, k (port i) = D (ports i) := by
  have closed := PlanarGraphBoundaryClosure.rotation_closed rotation cyclic planar
    r boundary distinct triangles
  rw [ordered] at closed
  exact compatible H ports closed l C initial

end FourColor.StripAlternatingReconstruction
