import Mettapedia.GraphTheory.FourColor.OpenTangleDartRecognition
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexOccurrence
import Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseReduction
import Mettapedia.GraphTheory.FourColor.StoppedCapUniversalRepair

/-!
# The literal stopping ring and its retained caps

The thirty-six deleted source vertices are an exact width-eighteen open ring.
The correspondence preserves every dart, internal edge pairing, vertex
rotation and ordered boundary port. Sewing that ring to its literal
complement reconstructs the source without a connectivity assumption on
the complement. The universal smaller-colouring repair is transported to
the same sewn representation. Uniform family geometry is a further step.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedResidualRingOccurrence

open CubicRotationByteCertificate
open StoppedRowCommandConsumers.Residual228
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24ComplementaryShoreBoundaryOrder GoertzelV24DeletedRegionRotationSplice
open GoertzelV24VertexSideReassembly
open GoertzelV24TwoEdgeCutMinimality SerialTangleSmallCutTransfer

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def deleted : Finset (Fin 228) := Finset.univ.filter (fun v => ¬ keep v)

abbrev insideKeep := deletedSideKeep deleted

instance : DecidablePred insideKeep := fun v => inferInstanceAs (Decidable (¬ v ∉ deleted))

theorem inside_iff (v : Fin 228) : insideKeep v ↔ ¬ keep v := by
  simp [insideKeep, deletedSideKeep, deletedRegionKeep, deleted]

abbrev piece := asOpen (ZigzagRing.ring 18)

def vertexIndex : ZigzagRing.Vtx 18 → Nat
  | .inl i => 2 * i.val
  | .inr i => 2 * i.val + 1

def rawVertex (v : ZigzagRing.Vtx 18) : Fin 228 :=
  Fin.ofNat 228 (row.read (vertexIndex v))

def dartIndex : ZigzagRing.AllDart 18 → Nat
  | .inl (.inl (i, false)) => i.val
  | .inl (.inl (i, true)) => 18 + i.val
  | .inl (.inr (i, false)) => 36 + i.val
  | .inl (.inr (i, true)) => 54 + i.val
  | .inr (.inl i) => 72 + i.val
  | .inr (.inr i) => 90 + i.val

def dartTablePage0 : ByteArray := ByteArray.mk #[
  5, 0, 50, 0, 58, 1, 62, 1, 42, 1, 15, 1, 5, 1, 231, 0, 213, 0, 207, 0, 186, 0, 147, 0, 141, 0, 124, 0, 97, 0, 87, 0,
  57, 0, 6, 0, 36, 0, 43, 0, 65, 1, 46, 1, 40, 1, 19, 1, 236, 0, 230, 0, 211, 0, 184, 0, 176, 0, 146, 0, 128, 0, 122, 0,
  101, 0, 62, 0, 53, 0, 2, 0, 37, 0, 44, 0, 66, 1, 44, 1, 38, 1, 17, 1, 234, 0, 228, 0, 212, 0, 185, 0, 174, 0, 144, 0,
  126, 0, 120, 0, 99, 0, 60, 0, 51, 0, 0, 0, 48, 0, 56, 1, 63, 1, 43, 1, 16, 1, 6, 1, 232, 0, 214, 0, 208, 0, 187, 0
]

def dartTablePage1 : ByteArray := ByteArray.mk #[
  148, 0, 142, 0, 125, 0, 98, 0, 88, 0, 58, 0, 7, 0, 3, 0, 4, 0, 49, 0, 57, 1, 64, 1, 41, 1, 14, 1, 7, 1, 233, 0,
  215, 0, 209, 0, 188, 0, 149, 0, 143, 0, 123, 0, 96, 0, 89, 0, 59, 0, 8, 0, 38, 0, 42, 0, 67, 1, 45, 1, 39, 1, 18, 1,
  235, 0, 229, 0, 210, 0, 183, 0, 175, 0, 145, 0, 127, 0, 121, 0, 100, 0, 61, 0, 52, 0, 1, 0
]

def dartTable : Table where
  size := 108
  pages p := match p with
    | 0 => dartTablePage0
    | 1 => dartTablePage1
    | _ => ByteArray.empty

def inverseDartWord : ByteArray := ByteArray.mk #[
  53, 107, 35, 71, 72, 0, 17, 70, 89, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 18, 36, 90, 255, 255, 255, 91, 19, 37, 255, 255, 255, 54, 73, 1, 52, 106, 34, 255, 255, 255, 16, 69, 88, 51, 105, 33, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 15, 68, 87, 255, 255, 255, 255, 255, 255,
  86, 14, 67, 50, 104, 32, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 49, 103, 31, 85, 13, 66, 48, 102,
  30, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 12, 65, 84, 47, 101, 29, 11, 64, 83, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 46, 100, 28, 255, 255, 255, 255, 255, 255, 99, 27, 45, 10, 63, 82, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 9, 62, 81, 98, 26, 44, 8, 61, 80, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 43, 97, 25, 7, 60, 79, 42, 96, 24, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 6, 59, 78, 255, 255, 255, 255, 255, 255, 77, 5, 58, 41, 95, 23, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 40, 94, 22, 76, 4, 57, 39, 93, 21, 255, 255, 255, 255, 255, 255, 255, 255, 255, 55, 74, 2, 255, 255, 255, 3, 56,
  75, 20, 38, 92, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255
]


def rawDart (d : ZigzagRing.AllDart 18) : RS.D :=
  position 228 (dartTable.read (dartIndex d))


instance : StoppedCapDuals.Enumeration Bool :=
  ⟨[false, true], by intro b; cases b <;> simp⟩

instance {A B : Type} [StoppedCapDuals.Enumeration A] [StoppedCapDuals.Enumeration B] :
    StoppedCapDuals.Enumeration (A ⊕ B) :=
  ⟨(StoppedCapDuals.Enumeration.values.map Sum.inl) ++
      (StoppedCapDuals.Enumeration.values.map Sum.inr), by
    intro x
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr
        ⟨a, StoppedCapDuals.Enumeration.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr
        ⟨b, StoppedCapDuals.Enumeration.complete b, rfl⟩)⟩

def inverseVertex (v : Fin 228) : ZigzagRing.Vtx 18 :=
  if (chart.read v.val) % 2 = 0 then .inl (Fin.ofNat 18 (chart.read v.val / 2))
  else .inr (Fin.ofNat 18 (chart.read v.val / 2))

def inverseDart (d : RS.D) : ZigzagRing.AllDart 18 :=
  let j := (inverseDartWord.get! (index d)).toNat
  let i := Fin.ofNat 18 j
  if j < 18 then .inl (.inl (i, false))
  else if j < 36 then .inl (.inl (i, true))
  else if j < 54 then .inl (.inr (i, false))
  else if j < 72 then .inl (.inr (i, true))
  else if j < 90 then .inr (.inl i)
  else .inr (.inr i)

theorem vertex_left_inverse : Function.LeftInverse inverseVertex rawVertex := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

theorem vertex_right_inverse : ∀ v : Fin 228, ¬ keep v → rawVertex (inverseVertex v) = v := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

theorem vertex_checked :
    (∀ v, insideKeep (rawVertex v)) ∧ Function.Injective rawVertex ∧
      (∀ v : Fin 228, insideKeep v → ∃ w, rawVertex w = v) := by
  have h := StoppedCapDuals.allChecked_sound (fun v => ¬ keep (rawVertex v))
    (by decide +kernel)
  refine ⟨fun v => (inside_iff _).mpr (h v), vertex_left_inverse.injective, ?_⟩
  intro v hv
  exact ⟨inverseVertex v, vertex_right_inverse v ((inside_iff _).mp hv)⟩

theorem dart_left_inverse : Function.LeftInverse inverseDart rawDart := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

theorem dart_right_inverse : ∀ d : RS.D, ¬ keep d.1 → rawDart (inverseDart d) = d := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

theorem darts_checked :
    (∀ d, insideKeep (RS.vertOf (rawDart d))) ∧ Function.Injective rawDart ∧
      (∀ d : RS.D, insideKeep (RS.vertOf d) → ∃ w, rawDart w = d) := by
  have h := StoppedCapDuals.allChecked_sound (fun d => ¬ keep (rawDart d).1)
    (by decide +kernel)
  refine ⟨fun d => (inside_iff _).mpr (h d), dart_left_inverse.injective, ?_⟩
  intro d hd
  exact ⟨inverseDart d, dart_right_inverse d ((inside_iff _).mp hd)⟩

theorem incidence_checked :
    (∀ i, insideKeep (RS.vertOf (RS.alpha (rawDart (.inl i))))) ∧
      (∀ b, ¬ insideKeep (RS.vertOf (RS.alpha (rawDart (.inr b))))) ∧
      (∀ i, rawDart (.inl (piece.interiorAlpha i)) = RS.alpha (rawDart (.inl i))) ∧
      (∀ d, rawVertex (piece.vertOf d) = RS.vertOf (rawDart d)) ∧
      (∀ d, rawDart (piece.rho d) = RS.rho (rawDart d)) := by
  have hi := StoppedCapDuals.allChecked_sound
    (fun i => ¬ keep (RS.vertOf (RS.alpha (rawDart (.inl i))))) (by decide +kernel)
  have hb := StoppedCapDuals.allChecked_sound
    (fun b => keep (RS.vertOf (RS.alpha (rawDart (.inr b))))) (by decide +kernel)
  refine ⟨fun i => (inside_iff _).mpr (hi i),
    fun b h => ((inside_iff _).mp h) (hb b), ?_, ?_, ?_⟩
  all_goals exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

noncomputable def vertices : ZigzagRing.Vtx 18 ≃ {v : Fin 228 // insideKeep v} :=
  Equiv.ofBijective (fun v => ⟨rawVertex v, vertex_checked.1 v⟩) ⟨by
    intro v w h
    exact vertex_checked.2.1 (congrArg Subtype.val h), by
    intro v
    obtain ⟨w, hw⟩ := vertex_checked.2.2 v.1 v.2
    exact ⟨w, Subtype.ext hw⟩⟩

noncomputable def darts : ZigzagRing.AllDart 18 ≃ RetainedDart RS insideKeep :=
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

def portIndex : Fin 18 ⊕ Fin 18 → Nat
  | .inl i => 2 * i.val
  | .inr i => 2 * i.val + 1

theorem raw_port_checked : ∀ b : Fin 18 ⊕ Fin 18,
    RS.alpha (rawDart (.inr b)) = position 228 (ports.read (portIndex b)) := by
  decide +kernel

theorem boundary_literal (b : Fin 18 ⊕ Fin 18) :
    (occurrence.boundary b).1.1 = rawDart (.inr b) := rfl

noncomputable abbrev matching :=
  OpenTangleVertexOccurrence.ports RS deleted root piece occurrence

/-- The contextual matching uses the original thirty-six ordered cut darts. -/
theorem matching_literal (b : Fin 18 ⊕ Fin 18) :
    (matching b).1.1 = position 228 (ports.read (portIndex b)) := by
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
  obtain ⟨_, full, _, _, _, hc⟩ := StoppedCapUniversalRepair.every_smaller_colouring f hf
  exact (OpenTangleVertexOccurrence.colorable_iff RS deleted root piece occurrence (.inl 0)).mpr
    ⟨full, hc⟩

end Mettapedia.GraphTheory.FourColor.StoppedResidualRingOccurrence
