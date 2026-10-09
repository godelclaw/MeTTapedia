import MettapediaFourColor.GrownCapFolds

/-! # Structural repair of every proper colouring on the first grown cap

The planar selector reaches one of four pair-equality frames. Four native
joint witnesses connect these frames through a fifth one. Exact quotient
histories lift as histories of actual original components. Neither an input
colour pattern nor a successful repair history is assumed.

The identification quotients are auxiliary graphs, not asserted planar
smaller maps. Physical source-map reconstruction is a separate obligation.
-/

namespace FourColor.GrownCapRepair

open SimpleGraph Mettapedia.GraphTheory.FourColor
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open GrownCapGeometry GrownCapFolds

theorem through_join (j : Fin 4) (C D : cap.Coloring Color)
    (hC : C (left (joinLeft j)) = C (right (joinLeft j)))
    (hD : D (left (joinRight j)) = D (right (joinRight j))) :
    D ∈ cap.KempeClosure C := by
  obtain ⟨Z,hZ0,hZ1⟩ := joint_witness j
  exact (frame_connected _ C Z hC hZ0).trans (frame_connected _ Z D hZ1 hD)

/-- All five frames reach the same actual bridge colouring. The only
nontrivial tree path passes through frame one; its middle witness is shared. -/
theorem to_bridge (f : Fin 5) (C B : cap.Coloring Color)
    (hC : C (left f) = C (right f)) (hB : B (left 4) = B (right 4)) :
    B ∈ cap.KempeClosure C := by
  fin_cases f
  · exact through_join 0 C B hC hB
  · exact through_join 1 C B hC hB
  · exact through_join 2 C B hC hB
  · obtain ⟨Z,hZ3,hZ1⟩ := joint_witness 3
    have first := through_join 3 C Z hC hZ1
    have second := through_join 1 Z B hZ1 hB
    exact first.trans second
  · exact frame_connected 4 C B hC hB

/-- The four selected incidences are exactly the first four identification
charts. This retains the same ordered observations, not their marginals. -/
theorem selected_frame (C : cap.Coloring Color) (selected : cells.Foldable C) :
    ∃ f : Fin 5, C (left f) = C (right f) := by
  rcases selected with h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h.symm⟩

/-- Every two proper inputs have a finite compatible physical history.
The common witness is constructed by elimination, not supplied as data. -/
theorem connected (C D : cap.Coloring Color) :
    D ∈ cap.KempeClosure C := by
  obtain ⟨C',hC,_,chosenC⟩ := every_input_selects (by decide +kernel) C
  obtain ⟨D',hD,_,chosenD⟩ := every_input_selects (by decide +kernel) D
  obtain ⟨f,compatibleC⟩ := selected_frame C' chosenC
  obtain ⟨g,compatibleD⟩ := selected_frame D' chosenD
  obtain ⟨B,hB⟩ := native_witness
  have start : C' ∈ cap.KempeClosure C := nonempty_history_iff.mp ⟨hC⟩
  have finish : D ∈ cap.KempeClosure D' :=
    SimpleGraph.KempeClosure.mem_symm (nonempty_history_iff.mp ⟨hD⟩)
  exact start.trans ((to_bridge f C' B compatibleC hB).trans
    ((SimpleGraph.KempeClosure.mem_symm (to_bridge g D' B compatibleD hB)).trans finish))

theorem every_input_history (C D : cap.Coloring Color) :
    Nonempty (History C D) := nonempty_history_iff.mpr (connected C D)

theorem native_colourable : Nonempty (cap.Coloring Color) := by
  obtain ⟨C,_⟩ := native_witness
  exact ⟨C⟩

end FourColor.GrownCapRepair
