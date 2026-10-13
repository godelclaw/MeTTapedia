import Mettapedia.GraphTheory.FourColor.KempeDefectCutLaw
import Mettapedia.GraphTheory.FourColor.FullereneL0ColourContract
import Mettapedia.GraphTheory.Kempe.Boundary
import Mettapedia.GraphTheory.Kempe.Symm
import Mathlib.Tactic.FinCases

/-! # A defect-monotone L0 repair obstruction

Three complete incidence fields and their palette permutations form an
invariant under every component switch that does not increase total
defect count.
No field in the invariant extends through the literal L0 rim. The history
length is unrestricted. This does not exclude unrestricted L0 repair.
The endpoint rotations and fullerene guards are checked separately by the
source replay; this module certifies the literal incidence obstruction.
-/

namespace Mettapedia.GraphTheory.FourColor.L0DefectMonotoneTrap

open GoertzelV24ForkInterfaceSupport IncidenceKempeSwitch KempeChainCertificate
open KempeDefectCutLaw FullereneL0ColourContract
open GoertzelV24PortTangleGluing

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Vertex := Fin 36
abbrev Edge := Fin 57
abbrev Internal := Fin 51

def inc : Edge → Finset Vertex := ![{0, 1}, {0, 12}, {0, 21}, {1, 14}, {1, 19}, {2, 4}, {2, 22}, {2, 30}, {3, 4}, {3, 10}, {3, 27}, {5, 6}, {5, 9}, {5, 23}, {6, 7}, {6, 15}, {7, 8}, {7, 13}, {8, 9}, {8, 11}, {9, 10}, {11, 12}, {12, 13}, {13, 17}, {14, 17}, {14, 35}, {15, 16}, {15, 24}, {16, 17}, {16, 26}, {18, 19}, {18, 22}, {18, 28}, {19, 20}, {20, 21}, {23, 24}, {23, 27}, {24, 25}, {25, 26}, {25, 32}, {26, 34}, {27, 31}, {28, 29}, {28, 35}, {29, 30}, {29, 33}, {30, 31}, {31, 32}, {32, 33}, {33, 34}, {34, 35}, {10}, {4}, {22}, {20}, {21}, {11}]

def star : Vertex → Fin 3 → Edge := ![![1, 2, 0], ![0, 4, 3], ![6, 5, 7], ![10, 8, 9], ![8, 5, 52], ![12, 11, 13], ![11, 14, 15], ![17, 14, 16], ![16, 18, 19], ![18, 12, 20], ![20, 9, 51], ![56, 21, 19], ![21, 1, 22], ![22, 23, 17], ![24, 3, 25], ![27, 15, 26], ![26, 28, 29], ![28, 23, 24], ![31, 32, 30], ![30, 4, 33], ![33, 34, 54], ![34, 2, 55], ![53, 6, 31], ![36, 13, 35], ![35, 27, 37], ![37, 38, 39], ![38, 29, 40], ![41, 10, 36], ![43, 32, 42], ![42, 44, 45], ![44, 7, 46], ![46, 41, 47], ![47, 39, 48], ![48, 49, 45], ![49, 40, 50], ![50, 25, 43]]

def ends : Internal → Vertex × Vertex := ![(0, 1), (0, 12), (0, 21), (1, 14), (1, 19), (2, 4), (2, 22), (2, 30), (3, 4), (3, 10), (3, 27), (5, 6), (5, 9), (5, 23), (6, 7), (6, 15), (7, 8), (7, 13), (8, 9), (8, 11), (9, 10), (11, 12), (12, 13), (13, 17), (14, 17), (14, 35), (15, 16), (15, 24), (16, 17), (16, 26), (18, 19), (18, 22), (18, 28), (19, 20), (20, 21), (23, 24), (23, 27), (24, 25), (25, 26), (25, 32), (26, 34), (27, 31), (28, 29), (28, 35), (29, 30), (29, 33), (30, 31), (31, 32), (32, 33), (33, 34), (34, 35)]

def shoreEdges : Finset Internal := {1, 2, 5, 6, 8, 9, 18, 19, 20, 21, 30, 31, 33, 34}

def palette : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]]

def representative : Fin 3 → Edge → Fin 3 := ![![0, 1, 2, 1, 2, 0, 2, 1, 1, 2, 0, 2, 1, 0, 1, 0, 0, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 2, 0, 0, 1, 2, 1, 0, 1, 2, 0, 1, 2, 2, 1, 1, 0, 0, 2, 2, 0, 1, 0, 1, 1, 2, 0, 2, 1, 0], ![0, 1, 2, 1, 2, 1, 2, 0, 0, 2, 1, 2, 0, 1, 0, 1, 1, 2, 2, 0, 1, 2, 0, 1, 0, 2, 0, 2, 2, 1, 1, 0, 2, 0, 1, 0, 2, 1, 0, 2, 2, 0, 0, 1, 1, 2, 2, 1, 0, 1, 0, 0, 2, 1, 2, 0, 1], ![0, 1, 2, 2, 1, 2, 1, 0, 0, 1, 2, 1, 0, 2, 0, 2, 2, 1, 1, 0, 2, 2, 0, 2, 0, 1, 0, 1, 1, 2, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 2, 0, 2, 0, 0, 1, 2, 2, 0, 1]]

def assignment (t : Fin 3) (p : Fin 6) (e : Edge) : Fin 3 :=
  palette p (representative t e)

def spin (a : Edge → Fin 3) (v : Vertex) : Bool :=
  cyclicOrientation (a (star v 0)) (a (star v 1)) (a (star v 2))

def total (a : Edge → Fin 3) : ℤ := count Finset.univ ends (spin a)
def shore (a : Edge → Fin 3) : ℤ := count shoreEdges ends (spin a)

/-- Strict total progress takes precedence over the hole tie-break. -/
def NonWorsening (a b : Edge → Fin 3) : Prop :=
  total b < total a ∨ total b = total a ∧ shore a ≤ shore b
  deriving Decidable

theorem incidence_data :
    (∀ e : Internal, inc ⟨e.val, by omega⟩ = {(ends e).1, (ends e).2} ∧
      (ends e).1 ≠ (ends e).2) ∧
    (∀ v i, v ∈ inc (star v i)) ∧
    (∀ v, Function.Injective (star v)) := by decide +kernel

theorem assignment_proper (t : Fin 3) (p : Fin 6) :
    Proper inc Finset.univ (assignment t p) := by
  revert t p
  decide +kernel

abbrev Field := (IncidenceKempeSwitch.graph inc Finset.univ).Coloring (Fin 3)

def base : Field := colouring inc Finset.univ (assignment 0 0) (assignment_proper 0 0)

def Trapped (C : Field) : Prop := ∃ t p, ∀ e, C e = assignment t p e

theorem base_trapped : Trapped base := ⟨0, 0, fun _ => rfl⟩

private def channels : Fin 3 → Fin 3 → Fin 4 → List Edge := ![![![[0, 1, 22, 23, 24, 3], [5, 7, 44, 42, 43, 50, 49, 48, 47, 41, 10, 8], [51, 20, 12, 13, 35, 37, 38, 29, 26, 15, 14, 16, 19, 56], [53, 31, 30, 33, 34, 55]], ![[54, 34, 2, 0, 4, 30, 32, 43, 25, 24, 28, 29, 40, 49, 45, 44, 46, 47, 39, 37, 27, 15, 11, 13, 36, 10, 9, 20, 18, 16, 17, 22, 21, 56], [52, 5, 6, 53], [], []], ![[54, 33, 4, 3, 25, 50, 40, 38, 39, 48, 45, 42, 32, 31, 6, 7, 46, 41, 36, 35, 27, 26, 28, 23, 17, 14, 11, 12, 18, 19, 21, 1, 2, 55], [51, 9, 8, 52], [], []]], ![![[0, 1, 22, 23, 24, 3], [5, 7, 44, 42, 43, 50, 49, 48, 47, 41, 10, 8], [51, 20, 12, 13, 35, 37, 38, 29, 26, 15, 14, 16, 19, 56], [53, 31, 30, 33, 34, 55]], ![[54, 33, 4, 0, 2, 55], [6, 7, 46, 41, 36, 35, 27, 26, 28, 24, 25, 50, 40, 38, 39, 48, 45, 42, 32, 31], [51, 9, 8, 52], [11, 12, 18, 19, 21, 22, 17, 14]], ![[54, 34, 2, 1, 21, 56], [3, 4, 30, 32, 43, 25], [52, 5, 6, 53], [9, 10, 36, 13, 11, 15, 27, 37, 39, 47, 46, 44, 45, 49, 40, 29, 28, 23, 17, 16, 18, 20]]], ![![[55, 34, 33, 4, 0, 1, 22, 17, 14, 11, 12, 18, 19, 56], [6, 7, 46, 41, 36, 35, 27, 26, 28, 24, 25, 50, 40, 38, 39, 48, 45, 42, 32, 31], [51, 9, 8, 52], []], ![[51, 20, 12, 13, 35, 37, 38, 29, 26, 15, 14, 16, 19, 21, 22, 23, 24, 3, 0, 2, 55], [5, 7, 44, 42, 43, 50, 49, 48, 47, 41, 10, 8], [53, 31, 30, 33, 54], []], ![[54, 34, 2, 1, 21, 56], [3, 4, 30, 32, 43, 25], [52, 5, 6, 53], [9, 10, 36, 13, 11, 15, 27, 37, 39, 47, 46, 44, 45, 49, 40, 29, 28, 23, 17, 16, 18, 20]]]]

private def pairIndex (p : Fin 6) (r s : Fin 3) : Fin 3 :=
  if (palette p 0 = r ∨ palette p 0 = s) ∧
      (palette p 1 = r ∨ palette p 1 = s) then 0
  else if (palette p 0 = r ∨ palette p 0 = s) ∧
      (palette p 2 = r ∨ palette p 2 = s) then 1 else 2

private def channel (t : Fin 3) (p : Fin 6) (r s : Fin 3) (i : Fin 4) : List Edge :=
  channels t (pairIndex p r s) i

set_option synthInstance.maxSize 2048 in
private theorem channel_geometry : ∀ t p r s i, r ≠ s →
    (channel t p r s i).IsChain (IncidenceKempeSwitch.graph inc Finset.univ).Adj ∧
    (∀ e ∈ channel t p r s i, assignment t p e = r ∨ assignment t p e = s) ∧
    (∀ e ∈ channel t p r s i, ∀ f,
      (IncidenceKempeSwitch.graph inc Finset.univ).Adj e f →
      (assignment t p f = r ∨ assignment t p f = s) → f ∈ channel t p r s i) := by
  have connected : ∀ t p r s i, r ≠ s →
      (channel t p r s i).IsChain (IncidenceKempeSwitch.graph inc Finset.univ).Adj := by
    decide +kernel
  have active : ∀ t p r s i, r ≠ s →
      ∀ e ∈ channel t p r s i, assignment t p e = r ∨ assignment t p e = s := by
    decide +kernel
  have closed : ∀ t p r s i, r ≠ s → ∀ e ∈ channel t p r s i, ∀ f,
      (IncidenceKempeSwitch.graph inc Finset.univ).Adj e f →
      (assignment t p f = r ∨ assignment t p f = s) → f ∈ channel t p r s i := by
    decide +kernel
  exact fun t p r s i pair =>
    ⟨connected t p r s i pair, active t p r s i pair, closed t p r s i pair⟩

private theorem channels_complete : ∀ t p r s e, r ≠ s →
    (assignment t p e = r ∨ assignment t p e = s) →
    ∃ i, e ∈ channel t p r s i := by decide +kernel

private def changed (t : Fin 3) (p : Fin 6) (r s : Fin 3) (i : Fin 4) (e : Edge) : Fin 3 :=
  if e ∈ channel t p r s i then Equiv.swap r s (assignment t p e)
  else assignment t p e

/-- Only the complete current channels of the three representatives are
checked. No enumeration of all exterior colourings is used. -/
private theorem switch_certificate : ∀ t p r s i, r ≠ s →
    total (changed t p r s i) ≤ total (assignment t p) →
    ∃ u q, ∀ e, changed t p r s i e = assignment u q e := by decide +kernel

/-- Every admissible physical single-component step stays in the invariant. -/
theorem trapped_switch_of_total (C : Field) (r s : Fin 3)
    (K : (C.bicoloredSubgraph r s).ConnectedComponent)
    (trapped : Trapped C) (progress : total (C.swapOnKempeComponent r s K) ≤ total C) :
    Trapped (C.swapOnKempeComponent r s K) := by
  classical
  obtain ⟨t, p, hC⟩ := trapped
  by_cases pair : r = s
  · subst s
    rw [C.swapOnKempeComponent_self]
    exact ⟨t, p, hC⟩
  obtain ⟨x, hx, rfl⟩ := C.exists_eq_mk_of_kempeComponent K
  have activeX : assignment t p x = r ∨ assignment t p x = s := by simpa [hC] using hx
  obtain ⟨i, hi⟩ := channels_complete t p r s x pair activeX
  obtain ⟨connected, active, closed⟩ := channel_geometry t p r s i pair
  have activeC : ∀ e ∈ channel t p r s i, C e = r ∨ C e = s := by
    intro e he
    rw [hC e]
    exact active e he
  have closedC : ∀ e ∈ channel t p r s i, ∀ f,
      (IncidenceKempeSwitch.graph inc Finset.univ).Adj e f →
      (C f = r ∨ C f = s) → f ∈ channel t p r s i := by
    intro e he f hef hf
    rw [hC f] at hf
    exact closed e he f hef hf
  have actual : (fun e => C.swapOnKempeComponent r s
      ((C.bicoloredSubgraph r s).connectedComponentMk ⟨x, hx⟩) e) = changed t p r s i := by
    funext e
    rw [C.swap_apply_of_chain r s _ _ connected activeC closedC hi
      (C.mem_kempeComponentSet_self hx) e, hC e]
    rfl
  have old : (C : Edge → Fin 3) = assignment t p := funext hC
  have eligible : total (changed t p r s i) ≤ total (assignment t p) := by
    simpa only [old, actual] using progress
  obtain ⟨u, q, huq⟩ := switch_certificate t p r s i pair eligible
  exact ⟨u, q, fun e => (congrFun actual e).trans (huq e)⟩

/-- The more restrictive shore tie-break is also trapped. -/
theorem trapped_switch (C : Field) (r s : Fin 3)
    (K : (C.bicoloredSubgraph r s).ConnectedComponent)
    (trapped : Trapped C) (progress : NonWorsening C (C.swapOnKempeComponent r s K)) :
    Trapped (C.swapOnKempeComponent r s K) := by
  apply trapped_switch_of_total C r s K trapped
  rcases progress with decrease | ⟨same, _⟩
  · exact decrease.le
  · exact same.le


def colour (c : Fin 3) : Color := ![red, blue, purple] c

def word (a : Edge → Fin 3) : Word := fun p => colour (a ⟨51 + p.val, by omega⟩)

def ExtendsRim (C : Field) : Prop := ∃ x, NewExtension (word C) x

theorem input_extends_path : OldExtension (word base) ![purple,red,blue] := by decide +kernel

private theorem blocked_seeds : ∀ t p a b,
    ¬ NewExtension (word (assignment t p)) (seedEdges (word (assignment t p)) a b) := by
  decide +kernel

theorem trapped_no_rim (C : Field) (trapped : Trapped C) : ¬ ExtendsRim C := by
  obtain ⟨t, p, hC⟩ := trapped
  have old : (C : Edge → Fin 3) = assignment t p := funext hC
  rintro ⟨x, hx⟩
  rw [old] at hx
  have hs := hx
  rw [extension_seed hx] at hs
  exact blocked_seeds t p _ _ hs

/-- No length bound is imposed on the physical history. Temporary increases
in the specified score are the only excluded moves. -/
theorem no_monotone_history_repair {C : Field}
    (history : Relation.ReflTransGen (fun X Y : Field =>
      (IncidenceKempeSwitch.graph inc Finset.univ).KempeStep X Y ∧ NonWorsening X Y) base C) :
    ¬ ExtendsRim C := by
  apply trapped_no_rim C
  induction history with
  | refl => exact base_trapped
  | tail _ step ih =>
      obtain ⟨⟨r,s,K,rfl⟩,progress⟩ := step
      exact trapped_switch _ _ _ _ ih progress

/-- Every physical repair of this path input must increase total defects
at some step. Boundary observations and history length remain unrestricted. -/
theorem no_total_nonincreasing_history_repair {C : Field}
    (history : Relation.ReflTransGen (fun X Y : Field =>
      (IncidenceKempeSwitch.graph inc Finset.univ).KempeStep X Y ∧ total Y ≤ total X) base C) :
    ¬ ExtendsRim C := by
  apply trapped_no_rim C
  induction history with
  | refl => exact base_trapped
  | tail _ step ih =>
      obtain ⟨⟨r,s,K,rfl⟩,progress⟩ := step
      exact trapped_switch_of_total _ _ _ _ ih progress


theorem trapped_scores : ∀ t p, total (assignment t p) = 23 ∧ (shore (assignment t p) = 6 ∨ shore (assignment t p) = 4) := by
  decide +kernel

def afterFirstAssignment (e : Edge) : Fin 3 :=
  if e ∈ ([51, 20, 12, 13, 35, 37, 38, 29, 26, 15, 14, 16, 19, 56] : List Edge) then Equiv.swap 0 1 (assignment 0 0 e) else assignment 0 0 e

def afterFirst : Field :=
  colouring inc Finset.univ afterFirstAssignment (by decide +kernel)

def afterSecondAssignment (e : Edge) : Fin 3 :=
  if e ∈ ([51, 9, 10, 36, 35, 27, 26, 28, 24, 25, 43, 32, 30, 4, 0, 2, 34, 54] : List Edge) then Equiv.swap 0 2 (afterFirstAssignment e) else afterFirstAssignment e

def afterSecond : Field :=
  colouring inc Finset.univ afterSecondAssignment (by decide +kernel)

def firstComponent : (base.bicoloredSubgraph 0 1).ConnectedComponent :=
  (base.bicoloredSubgraph 0 1).connectedComponentMk ⟨51, Or.inr rfl⟩

def secondComponent : (afterFirst.bicoloredSubgraph 0 2).ConnectedComponent :=
  (afterFirst.bicoloredSubgraph 0 2).connectedComponentMk ⟨51, Or.inl rfl⟩

theorem first_is_actual : afterFirst = base.swapOnKempeComponent 0 1 firstComponent := by
  apply DFunLike.ext
  intro e
  rw [base.swap_apply_of_chain 0 1 firstComponent ([51, 20, 12, 13, 35, 37, 38, 29, 26, 15, 14, 16, 19, 56] : List Edge)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide : (51 : Edge) ∈ ([51, 20, 12, 13, 35, 37, 38, 29, 26, 15, 14, 16, 19, 56] : List Edge))
    (base.mem_kempeComponentSet_self (Or.inr rfl)) e]
  revert e
  decide +kernel

theorem second_is_actual : afterSecond = afterFirst.swapOnKempeComponent 0 2 secondComponent := by
  apply DFunLike.ext
  intro e
  rw [afterFirst.swap_apply_of_chain 0 2 secondComponent ([51, 9, 10, 36, 35, 27, 26, 28, 24, 25, 43, 32, 30, 4, 0, 2, 34, 54] : List Edge)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide : (51 : Edge) ∈ ([51, 9, 10, 36, 35, 27, 26, 28, 24, 25, 43, 32, 30, 4, 0, 2, 34, 54] : List Edge))
    (afterFirst.mem_kempeComponentSet_self (Or.inl rfl)) e]
  revert e
  decide +kernel

/-- The very same supplied path field has an unrestricted physical repair. -/
theorem unrestricted_history : Nonempty (History base afterSecond) := by
  have first : Step base afterFirst := by
    rw [first_is_actual]
    exact .switch base 0 1 firstComponent
  have second : Step afterFirst afterSecond := by
    rw [second_is_actual]
    exact .switch afterFirst 0 2 secondComponent
  exact ⟨.cons first (.cons second (.refl _))⟩

/-- Actual current port colours have a literal nine-edge rim completion. -/
theorem unrestricted_rim : ExtendsRim afterSecond :=
  ⟨![blue,red,blue,purple,blue,red,purple,red,purple], by decide +kernel⟩

theorem unrestricted_costs :
    total base = 23 ∧ total afterFirst = 26 ∧ total afterSecond = 28 ∧
      shore base = 6 ∧ shore afterFirst = 6 ∧ shore afterSecond = 8 := by decide +kernel

end Mettapedia.GraphTheory.FourColor.L0DefectMonotoneTrap
