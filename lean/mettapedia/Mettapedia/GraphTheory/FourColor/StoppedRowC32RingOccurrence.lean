import Mettapedia.GraphTheory.FourColor.OpenTangleDartRecognition
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexOccurrence
import Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseReduction
import Mettapedia.GraphTheory.FourColor.StoppedRowC32UniversalRepair

/-!
# The literal stopping ring and its retained caps

The twelve deleted source vertices are an exact width-six open ring.
The correspondence preserves every dart, internal edge pairing, vertex
rotation and ordered boundary port. Sewing that ring to its literal
complement reconstructs the source without a connectivity assumption on
the complement. The universal smaller-colouring repair is transported to
the same sewn representation. Uniform family geometry is a further step.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedRowC32RingOccurrence

open CubicRotationByteCertificate
open StoppedRowCommandConsumers.ChordedC32
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24ComplementaryShoreBoundaryOrder GoertzelV24DeletedRegionRotationSplice
open GoertzelV24VertexSideReassembly
open GoertzelV24TwoEdgeCutMinimality SerialTangleSmallCutTransfer

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def deleted : Finset (Fin 32) := Finset.univ.filter (fun v => ¬ keep v)

abbrev insideKeep := deletedSideKeep deleted

instance : DecidablePred insideKeep := fun v => inferInstanceAs (Decidable (¬ v ∉ deleted))

theorem inside_iff (v : Fin 32) : insideKeep v ↔ ¬ keep v := by
  simp [insideKeep, deletedSideKeep, deletedRegionKeep, deleted]

abbrev piece := asOpen (ZigzagRing.ring 6)

def vertexIndex : ZigzagRing.Vtx 6 → Nat
  | .inl i => 2 * i.val
  | .inr i => 2 * i.val + 1

def rawVertex (v : ZigzagRing.Vtx 6) : Fin 32 :=
  Fin.ofNat 32 (row.read (vertexIndex v))

def dartIndex : ZigzagRing.AllDart 6 → Nat
  | .inl (.inl (i, false)) => i.val
  | .inl (.inl (i, true)) => 6 + i.val
  | .inl (.inr (i, false)) => 12 + i.val
  | .inl (.inr (i, true)) => 18 + i.val
  | .inr (.inl i) => 24 + i.val
  | .inr (.inr i) => 30 + i.val

/-- Actual ambient dart indices, in the displayed ring coordinates. -/
def dartWord : ByteArray := ByteArray.mk #[
  0, 14, 56, 95, 66, 21, 3, 30, 78, 89, 44, 8,
  4, 31, 79, 87, 42, 6, 12, 54, 93, 67, 22, 1,
  2, 13, 55, 94, 68, 23, 5, 32, 80, 88, 43, 7
]

def rawDart (d : ZigzagRing.AllDart 6) : RS.D :=
  position 32 ((dartWord.get! (dartIndex d)).toNat)

theorem vertex_checked :
    (∀ v, insideKeep (rawVertex v)) ∧ Function.Injective rawVertex ∧
      (∀ v : Fin 32, insideKeep v → ∃ w, rawVertex w = v) := by
  decide +kernel

theorem darts_checked :
    (∀ d, insideKeep (RS.vertOf (rawDart d))) ∧ Function.Injective rawDart ∧
      (∀ d : RS.D, insideKeep (RS.vertOf d) → ∃ w, rawDart w = d) := by
  decide +kernel

theorem incidence_checked :
    (∀ i, insideKeep (RS.vertOf (RS.alpha (rawDart (.inl i))))) ∧
      (∀ b, ¬ insideKeep (RS.vertOf (RS.alpha (rawDart (.inr b))))) ∧
      (∀ i, rawDart (.inl (piece.interiorAlpha i)) = RS.alpha (rawDart (.inl i))) ∧
      (∀ d, rawVertex (piece.vertOf d) = RS.vertOf (rawDart d)) ∧
      (∀ d, rawDart (piece.rho d) = RS.rho (rawDart d)) := by
  decide +kernel

noncomputable def vertices : ZigzagRing.Vtx 6 ≃ {v : Fin 32 // insideKeep v} :=
  Equiv.ofBijective (fun v => ⟨rawVertex v, vertex_checked.1 v⟩) ⟨by
    intro v w h
    exact vertex_checked.2.1 (congrArg Subtype.val h), by
    intro v
    obtain ⟨w, hw⟩ := vertex_checked.2.2 v.1 v.2
    exact ⟨w, Subtype.ext hw⟩⟩

noncomputable def darts : ZigzagRing.AllDart 6 ≃ RetainedDart RS insideKeep :=
  Equiv.ofBijective (fun d => ⟨rawDart d, darts_checked.1 d⟩) ⟨by
    intro d e h
    exact darts_checked.2.1 (congrArg Subtype.val h), by
    intro d
    obtain ⟨w, hw⟩ := darts_checked.2.2 d.1 d.2
    exact ⟨w, Subtype.ext hw⟩⟩

def root : RetainedDart RS insideKeep :=
  ⟨rawDart (.inr (.inl 0)), darts_checked.1 _⟩

noncomputable def occurrence : OpenTangleIsomorphism.Iso piece
    (ofVertexSide RS insideKeep root) :=
  OpenTangleIsomorphism.ofRetainedDarts piece RS insideKeep root vertices darts
    incidence_checked.1 incidence_checked.2.1 incidence_checked.2.2.1
    (fun d => Subtype.ext (incidence_checked.2.2.2.1 d))
    (fun d => Subtype.ext (incidence_checked.2.2.2.2 d))

def portIndex : Fin 6 ⊕ Fin 6 → Nat
  | .inl i => 2 * i.val
  | .inr i => 2 * i.val + 1

theorem raw_port_checked : ∀ b : Fin 6 ⊕ Fin 6,
    RS.alpha (rawDart (.inr b)) = position 32 (ports.read (portIndex b)) := by
  decide +kernel

theorem boundary_literal (b : Fin 6 ⊕ Fin 6) :
    (occurrence.boundary b).1.1 = rawDart (.inr b) := rfl

noncomputable abbrev matching :=
  OpenTangleVertexOccurrence.ports RS deleted root piece occurrence

/-- The contextual matching uses the original twelve ordered cut darts. -/
theorem matching_literal (b : Fin 6 ⊕ Fin 6) :
    (matching b).1.1 = position 32 (ports.read (portIndex b)) := by
  change ((complementBoundaryAlphaEquiv RS deleted).symm (occurrence.boundary b)).1.1 = _
  rw [complementBoundaryAlphaEquiv_symm_val, boundary_literal]
  exact raw_port_checked b

noncomputable abbrev outside :=
  OpenTangleVertexOccurrence.outside RS deleted root piece occurrence (.inl 0)

noncomputable abbrev assembled :=
  OpenTangleVertexOccurrence.assembled RS deleted root piece occurrence (.inl 0)

noncomputable abbrev assemblyDarts :=
  OpenTangleVertexOccurrence.darts RS deleted root piece occurrence (.inl 0)

noncomputable abbrev assemblyVertices :=
  OpenTangleVertexOccurrence.vertices RS deleted root piece occurrence

theorem assembly_alpha (d : assembled.D) :
    assemblyDarts (assembled.alpha d) = RS.alpha (assemblyDarts d) :=
  OpenTangleVertexOccurrence.darts_alpha RS deleted root piece occurrence (.inl 0) d

theorem assembly_vertex (d : assembled.D) :
    assemblyVertices (assembled.vertOf d) = RS.vertOf (assemblyDarts d) :=
  OpenTangleVertexOccurrence.darts_vertex RS deleted root piece occurrence (.inl 0) d

theorem assembly_rotation (d : assembled.D) :
    assemblyDarts (assembled.rho d) = RS.rho (assemblyDarts d) :=
  OpenTangleVertexOccurrence.darts_rotation RS deleted root piece occurrence (.inl 0) d

/-- Exact sewing transports geometric data when established on the actual source. -/
theorem assembly_class (h : BridgelessSphericalCubicMapData RS) :
    BridgelessSphericalCubicMapData assembled :=
  OpenTangleVertexOccurrence.assembled_class RS deleted root piece occurrence (.inl 0) h

/-- The ring representation consumes the universal literal stopping repair. -/
theorem terminal_from_smaller
    (f : (small.rotation small_valid).EdgeColoring Color)
    (hf : (small.rotation small_valid).IsTaitEdgeColoring f) :
    RotationSystemTaitColorable assembled := by
  obtain ⟨_, full, _, _, _, _, hc⟩ := StoppedRowC32UniversalRepair.every_smaller_colouring f hf
  exact (OpenTangleVertexOccurrence.colorable_iff RS deleted root piece occurrence (.inl 0)).mpr
    ⟨full, hc⟩

end Mettapedia.GraphTheory.FourColor.StoppedRowC32RingOccurrence
