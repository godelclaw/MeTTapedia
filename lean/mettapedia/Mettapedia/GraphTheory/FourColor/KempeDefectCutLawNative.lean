import Mettapedia.GraphTheory.FourColor.KempeDefectCutLaw

/-! # Physical cut accounting on a native six-port exterior

The complete incidence and ordered cubic stars are those of the forty-vertex
source in `l0-defect-selector-input.json`, after its specified path is removed.
There are thirty-six cubic vertices, fifty-one internal edges and six ports.
Two actual component switches have defect costs 27, 28 and 26; the second
component is closed. This is an incidence and physical-history theorem.
Planarity and fullerene admissibility are checked separately by the source
replay; neither a general repair selector nor a coverage theorem is asserted.
-/

namespace Mettapedia.GraphTheory.FourColor.KempeDefectCutLawNative

open KempeDefectCutLaw IncidenceKempeSwitch GoertzelV24ForkInterfaceSupport
open KempeChainCertificate

abbrev Vertex := Fin 36
abbrev Edge := Fin 57
abbrev Internal := Fin 51

def inc : Edge → Finset Vertex :=
  ![{0, 1}, {0, 11}, {0, 20}, {1, 13}, {1, 18}, {2, 3}, {2, 24}, {2, 31}, {3, 22}, {4, 5}, {4, 8}, {4, 25}, {5, 6}, {5, 14}, {6, 7}, {6, 12}, {7, 8}, {7, 10}, {9, 10}, {9, 21}, {10, 11}, {11, 12}, {12, 16}, {13, 16}, {13, 35}, {14, 15}, {14, 26}, {15, 16}, {15, 28}, {17, 18}, {17, 24}, {17, 29}, {18, 19}, {19, 20}, {19, 23}, {20, 21}, {21, 22}, {22, 23}, {23, 24}, {25, 26}, {26, 27}, {27, 28}, {27, 32}, {28, 34}, {29, 30}, {29, 35}, {30, 31}, {30, 33}, {32, 33}, {33, 34}, {34, 35}, {8}, {25}, {32}, {31}, {3}, {9}]

def star : Vertex → Fin 3 → Edge :=
  ![![1, 2, 0], ![0, 4, 3], ![6, 5, 7], ![55, 5, 8], ![10, 9, 11], ![9, 12, 13], ![15, 12, 14], ![14, 16, 17], ![16, 10, 51], ![56, 19, 18], ![18, 20, 17], ![20, 1, 21], ![21, 22, 15], ![23, 3, 24], ![26, 13, 25], ![25, 27, 28], ![27, 22, 23], ![30, 31, 29], ![29, 4, 32], ![32, 33, 34], ![33, 2, 35], ![35, 19, 36], ![36, 8, 37], ![37, 38, 34], ![38, 6, 30], ![52, 11, 39], ![39, 26, 40], ![40, 41, 42], ![41, 28, 43], ![45, 31, 44], ![44, 46, 47], ![46, 7, 54], ![53, 42, 48], ![48, 49, 47], ![49, 43, 50], ![50, 24, 45]]

def ends : Internal → Vertex × Vertex :=
  ![(0, 1), (0, 11), (0, 20), (1, 13), (1, 18), (2, 3), (2, 24), (2, 31), (3, 22), (4, 5), (4, 8), (4, 25), (5, 6), (5, 14), (6, 7), (6, 12), (7, 8), (7, 10), (9, 10), (9, 21), (10, 11), (11, 12), (12, 16), (13, 16), (13, 35), (14, 15), (14, 26), (15, 16), (15, 28), (17, 18), (17, 24), (17, 29), (18, 19), (19, 20), (19, 23), (20, 21), (21, 22), (22, 23), (23, 24), (25, 26), (26, 27), (27, 28), (27, 32), (28, 34), (29, 30), (29, 35), (30, 31), (30, 33), (32, 33), (33, 34), (34, 35)]

def assignment : Edge → Fin 3 :=
  ![0, 1, 2, 1, 2, 1, 2, 0, 2, 0, 1, 2, 2, 1, 1, 0, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 2, 2, 1, 0, 1, 2, 1, 0, 2, 1, 0, 1, 0, 0, 1, 2, 0, 0, 1, 0, 2, 0, 1, 2, 1, 2, 1, 2, 1, 0, 0]

theorem star_data :
    (∀ v i, star v i ∈ (Finset.univ : Finset Edge)) ∧
    (∀ v i, v ∈ inc (star v i)) ∧
    (∀ v, Function.Injective (star v)) := by decide +kernel

/-- All fifty-one counted endpoints are the two actual incidences of their
literal internal edge, not a quotient identifying parallel edge positions. -/
theorem internal_endpoints : ∀ e : Internal,
    inc ⟨e.val, by omega⟩ = {(ends e).1, (ends e).2} ∧
      (ends e).1 ≠ (ends e).2 := by decide +kernel

theorem assignment_proper : Proper inc Finset.univ assignment := by decide +kernel

def base : (IncidenceKempeSwitch.graph inc Finset.univ).Coloring (Fin 3) :=
  colouring inc Finset.univ assignment assignment_proper

def afterFirstAssignment (e : Edge) : Fin 3 :=
  if e ∈ ({10, 11, 51, 52} : Finset Edge) then Equiv.swap 1 2 (assignment e)
  else assignment e

def afterFirst : (IncidenceKempeSwitch.graph inc Finset.univ).Coloring (Fin 3) :=
  colouring inc Finset.univ afterFirstAssignment (by decide +kernel)

def afterSecondAssignment (e : Edge) : Fin 3 :=
  if e ∈ ({9, 11, 13, 25, 28, 39, 40, 42, 43, 44, 45, 47, 48, 50} : Finset Edge) then Equiv.swap 0 1 (afterFirstAssignment e)
  else afterFirstAssignment e

def afterSecond : (IncidenceKempeSwitch.graph inc Finset.univ).Coloring (Fin 3) :=
  colouring inc Finset.univ afterSecondAssignment (by decide +kernel)

def firstComponent : (base.bicoloredSubgraph 1 2).ConnectedComponent :=
  (base.bicoloredSubgraph 1 2).connectedComponentMk ⟨51, Or.inr rfl⟩

def secondComponent : (afterFirst.bicoloredSubgraph 0 1).ConnectedComponent :=
  (afterFirst.bicoloredSubgraph 0 1).connectedComponentMk ⟨9, Or.inl rfl⟩

theorem first_is_actual : afterFirst = base.swapOnKempeComponent 1 2 firstComponent := by
  apply DFunLike.ext
  intro e
  rw [base.swap_apply_of_chain 1 2 firstComponent [51, 10, 11, 52]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide : (51 : Edge) ∈ [51, 10, 11, 52])
    (base.mem_kempeComponentSet_self (Or.inr rfl)) e]
  revert e
  decide +kernel

theorem second_is_actual :
    afterSecond = afterFirst.swapOnKempeComponent 0 1 secondComponent := by
  apply DFunLike.ext
  intro e
  rw [afterFirst.swap_apply_of_chain 0 1 secondComponent [9, 11, 39, 40, 42, 48, 47, 44, 45, 50, 43, 28, 25, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide : (9 : Edge) ∈ [9, 11, 39, 40, 42, 48, 47, 44, 45, 50, 43, 28, 25, 13])
    (afterFirst.mem_kempeComponentSet_self (Or.inl rfl)) e]
  revert e
  decide +kernel

set_option maxRecDepth 2048 in
theorem second_component_members (e : Edge) :
    e ∈ afterFirst.kempeComponentSet 0 1 secondComponent ↔
      e ∈ ([9, 11, 39, 40, 42, 48, 47, 44, 45, 50, 43, 28, 25, 13] : List Edge) :=
  afterFirst.kempe_component_iff_mem_chain 0 1 secondComponent
    [9, 11, 39, 40, 42, 48, 47, 44, 45, 50, 43, 28, 25, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide : (9 : Edge) ∈ [9, 11, 39, 40, 42, 48, 47, 44, 45, 50, 43, 28, 25, 13])
    (afterFirst.mem_kempeComponentSet_self (Or.inl rfl)) e

/-- None of the six actual port edges belongs to the second component. -/
theorem second_component_closed (p : Fin 6) :
    (⟨51 + p.val, by omega⟩ : Edge) ∉
      afterFirst.kempeComponentSet 0 1 secondComponent := by
  intro h
  have small : ∀ e ∈ ([9, 11, 39, 40, 42, 48, 47, 44, 45, 50, 43, 28, 25, 13] : List Edge),
      e.val < 51 := by decide +kernel
  have limit := small _ ((second_component_members _).mp h)
  change 51 + p.val < 51 at limit
  omega

theorem physical_history : Nonempty (KempeChainCertificate.History base afterSecond) := by
  have first : Step base afterFirst := by
    rw [first_is_actual]
    exact .switch base 1 2 firstComponent
  have second : Step afterFirst afterSecond := by
    rw [second_is_actual]
    exact .switch afterFirst 0 1 secondComponent
  exact ⟨.cons first (.cons second (.refl _))⟩

attribute [local instance] Classical.propDecidable

set_option maxRecDepth 2048 in
theorem first_accounted :
    count Finset.univ ends (orientation star afterFirst) =
      count Finset.univ ends (orientation star base) +
        cutSize Finset.univ ends (fun v => decide (Touches base 1 2 firstComponent v)) -
          2 * cutDefects Finset.univ ends (orientation star base)
            (fun v => decide (Touches base 1 2 firstComponent v)) := by
  classical
  rw [first_is_actual]
  exact switch_count star star_data.1 star_data.2.1 star_data.2.2
    base 1 2 firstComponent Finset.univ ends (by decide)

set_option maxRecDepth 2048 in
theorem second_accounted :
    count Finset.univ ends (orientation star afterSecond) =
      count Finset.univ ends (orientation star afterFirst) +
        cutSize Finset.univ ends (fun v => decide (Touches afterFirst 0 1 secondComponent v)) -
          2 * cutDefects Finset.univ ends (orientation star afterFirst)
            (fun v => decide (Touches afterFirst 0 1 secondComponent v)) := by
  classical
  rw [second_is_actual]
  exact switch_count star star_data.1 star_data.2.1 star_data.2.2
    afterFirst 0 1 secondComponent Finset.univ ends (by decide)

/-- The intermediate physical colouring has one more defect, and the next
closed-component switch removes two. These are exact current-field counts. -/
theorem costs :
    count Finset.univ ends (orientation star base) = 27 ∧
    count Finset.univ ends (orientation star afterFirst) = 28 ∧
    count Finset.univ ends (orientation star afterSecond) = 26 := by decide +kernel

end Mettapedia.GraphTheory.FourColor.KempeDefectCutLawNative
