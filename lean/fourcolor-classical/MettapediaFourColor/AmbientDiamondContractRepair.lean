import MettapediaFourColor.DiamondJointRepair
import MettapediaFourColor.GraphTraceAlignment
import MettapediaFourColor.PlanarGraphBoundaryClosure
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# The coupled diamond contract in an arbitrary actual disk exterior

The exterior graph retains every vertex and edge outside the four-vertex
diamond interior. Its canonical contraction identifies two pairs of boundary
vertices and adds the edge between the two distinct centre colours. A complete
colouring of that graph starts the existing coupled repair. The actual disk's
Kempe closure retains a genuine recoloured exterior witness; trace alignment
then reconstructs all four interior vertices jointly.

No exterior edge may collapse in a contracted pair. This is an explicit
geometric side condition, separate from disk recognition and occurrence supply.
The finite diamond argument is reused from the existing shared repair, and
disk closure reuses the Gonthier/Emery Kempe theorem. No original configuration
certificate is used. The result supplies compatible whole colourings; it does
not extract an executable sequence of exterior recolourings.
-/
namespace FourColor.AmbientDiamondContractRepair

open SimpleGraph KempeBoundarySplit
open Mettapedia.GraphTheory.FourColor

noncomputable section
attribute [local instance] Classical.propDecidable

variable {W : Type} [DecidableEq W] (H : SimpleGraph W) (port : Fin 8 → W)

def attachment (i : Fin 4) (v : W) : Prop :=
  ∃ j : Fin 8, port j = v ∧ DiamondBoundarySummary.attachments 1 1 i j

def source : SimpleGraph (W ⊕ Fin 4) :=
  DiamondBoundaryElimination.graph H (attachment port)

def label (v : W) : W :=
  if v = port 2 then port 0 else if v = port 6 then port 4 else v

def contracted : SimpleGraph W :=
  H.map (label port) ⊔ SimpleGraph.edge (port 0) (port 4)

def ports : List W := DiamondBoundarySummary.ports004.map port

variable (injective : Function.Injective port)

include injective in
theorem label_port (i : Fin 8) : label port (port i) =
    port (if i = 2 then 0 else if i = 6 then 4 else i) := by
  fin_cases i <;> simp [label, injective.eq_iff]

include injective in
theorem separated_of_no_chords
    (first : ¬ H.Adj (port 0) (port 2))
    (second : ¬ H.Adj (port 4) (port 6)) :
    ∀ u v, H.Adj u v → label port u ≠ label port v := by
  intro u v edge same
  have different := edge.ne
  have cross : port 0 ≠ port 4 := injective.ne (by decide)
  have reverseFirst := fun h : H.Adj (port 2) (port 0) => first h.symm
  have reverseSecond := fun h : H.Adj (port 6) (port 4) => second h.symm
  simp only [label] at same
  split_ifs at same <;> subst_vars <;> aesop

def exterior (separated : ∀ u v, H.Adj u v → label port u ≠ label port v)
    (C : (contracted H port).Coloring Color) : H.Coloring Color :=
  .mk (fun v => C (label port v)) (fun {u v} edge => C.valid
    (Or.inl (SimpleGraph.map_adj_apply' edge (separated u v edge))))

include injective in
theorem centre_ne (C : (contracted H port).Coloring Color) : C (port 0) ≠ C (port 4) := by
  apply C.valid
  exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, injective.ne (by decide)⟩)

include injective in
theorem reconstruct
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i + 1)))
    (separated : ∀ u v, H.Adj u v → label port u ≠ label port v)
    (closed : KempeClosed (GraphTrace H (ports port)))
    (C : (contracted H port).Coloring Color) :
    ∃ full : (source H port).Coloring Color,
      ∃ outside : H.Coloring Color, ∀ v, full (.inl v) = outside v := by
  let old := exterior H port separated C
  have atPort (i : Fin 8) : old (port i) =
      C (port (if i = 2 then 0 else if i = 6 then 4 else i)) :=
    congrArg C (label_port port injective i)
  have first : old (port 6) = old (port 4) := by simp only [atPort]; rfl
  have second : old (port 2) = old (port 0) := by simp only [atPort]; rfl
  have distinct : old (port 4) ≠ old (port 0) := by
    simpa [atPort] using (centre_ne H port injective C).symm
  have admissible : DiamondJointContract.Admissible
      (old (port 4)) (old (port 0)) (old (port 5)) (old (port 7))
        (old (port 1)) (old (port 3)) := by
    refine ⟨distinct, (old.valid (edges 4)).symm,
      (old.valid (edges 0)).symm, ?_, old.valid (edges 7), old.valid (edges 3), ?_⟩
    · simpa [first] using (old.valid (edges 6)).symm
    · simpa [second] using (old.valid (edges 2)).symm
  let et := trace ((ports port).map old)
  have initial : (cfmap cf004).map.CcRingTrace (cfcontract cf004) (cfring cf004).reverse et := by
    apply (DiamondJointContract.contractTrace_iff et).mpr
    refine ⟨old (port 4), old (port 0), old (port 5), old (port 7),
      old (port 1), old (port 3), admissible, ?_⟩
    simp only [et, ports, DiamondBoundarySummary.ports004, DiamondJointContract.boundary,
      List.map_cons, List.map_nil, first, second]
  have observed : GraphTrace H (ports port) et := ⟨old, rfl⟩
  obtain ⟨es, inside, outside⟩ :=
    DiamondJointRepair.contract_repair et initial _ closed observed
  obtain ⟨plan, insideTrace⟩ := (DiamondBoundarySummary.reference004 es).mp inside
  obtain ⟨outside, outsideTrace⟩ := outside
  obtain ⟨aligned, agrees⟩ := GraphTraceAlignment.align (ports port) outside
    (DiamondBoundarySummary.ports004.map plan.1) (by simp [ports])
    (outsideTrace.symm.trans insideTrace)
  have boundary (i : Fin 8) : aligned (port i) = plan.1 i := by
    have all : ∀ j ∈ DiamondBoundarySummary.ports004,
        aligned (port j) = plan.1 j := by
      rw [ports, List.map_map] at agrees
      exact List.map_inj_left.mp agrees
    exact all i (by fin_cases i <;> decide)
  let summary : DiamondBoundaryElimination.Summary (attachment port) aligned := {
    first := plan.2.first
    second := plan.2.second
    centres_ne := plan.2.centres_ne
    first_allowed := by
      rintro v ⟨j, rfl, attached⟩
      rw [boundary]
      exact plan.2.first_allowed j attached
    second_allowed := by
      rintro v ⟨j, rfl, attached⟩
      rw [boundary]
      exact plan.2.second_allowed j attached
    lower := ⟨plan.2.lower.val, by
      rintro v ⟨j, rfl, attached⟩
      rw [boundary]
      exact plan.2.lower.property.1 j attached,
      plan.2.lower.property.2⟩
    upper := ⟨plan.2.upper.val, by
      rintro v ⟨j, rfl, attached⟩
      rw [boundary]
      exact plan.2.upper.property.1 j attached,
      plan.2.upper.property.2⟩ }
  exact ⟨DiamondBoundaryElimination.reconstruct H (attachment port) aligned summary,
    aligned, fun _ => rfl⟩

variable [Fintype W] [DecidableRel H.Adj]

include injective in
theorem colourable
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i + 1)))
    (noFirstChord : ¬ H.Adj (port 0) (port 2))
    (noSecondChord : ¬ H.Adj (port 4) (port 6))
    (rotation : SimpleGraphDartRotation.Data H)
    (cyclic : rotation.IsVertexwiseCyclic)
    (planar : (SimpleGraphBridge.rotationHypermap rotation).Planar)
    (ring : List H.Dart)
    (boundary : IsCyclicChain (fun a b => b = rotation.toRotationSystem.phi a) ring)
    (distinct : ring.Nodup)
    (triangles : ∀ d, d ∉ ring → rotation.toRotationSystem.phi
      (rotation.toRotationSystem.phi (rotation.toRotationSystem.phi d)) = d)
    (ordered : ring.map (fun d => d.fst) = ports port)
    (smaller : (contracted H port).Colorable 4) : (source H port).Colorable 4 := by
  have closed := PlanarGraphBoundaryClosure.rotation_closed rotation cyclic planar
    ring boundary distinct triangles
  rw [ordered] at closed
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  let C := (contracted H port).recolorOfEmbedding e.symm.toEmbedding smaller.some
  obtain ⟨full, _, _⟩ := reconstruct H port injective edges
    (separated_of_no_chords H port injective noFirstChord noSecondChord) closed C
  exact ⟨(source H port).recolorOfEmbedding e.toEmbedding full⟩

end
end FourColor.AmbientDiamondContractRepair
