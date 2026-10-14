import Mettapedia.GraphTheory.FourColor.L0DefectMonotoneTrap
import Mettapedia.GraphTheory.FourColor.L0RimCoclosure

/-! # A facial-history obstruction with an unrestricted literal repair

The field has no nontrivial current component contained in any single
cut-open face, including the distinguished hole face. Hence no finite
history of those facial switches can finish. Two unrestricted actual
components reconstruct the literal larger rim.

The incidence is reused from the earlier native source. The source replay
identifies the complete face masks and independently checks both endpoint
rotations and fullerene guards. Those geometric checks are program evidence;
the arbitrary-length facial obstruction and actual repair are kernel proofs.
This does not refute unrestricted L0 selection.
-/

namespace Mettapedia.GraphTheory.FourColor.L0FacialHistoryObstruction

open L0DefectMonotoneTrap FullereneL0ColourContract IncidenceKempeSwitch
open GoertzelV24ForkInterfaceSupport GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def initialAssignment : Edge → Fin 3 := ![0, 1, 2, 1, 2, 2, 0, 1, 0, 1, 2, 0, 1, 2, 1, 2, 0, 2, 2, 1, 0, 2, 0, 1, 2, 0, 1, 0, 0, 2, 1, 2, 0, 0, 1, 1, 0, 2, 0, 1, 1, 1, 2, 1, 0, 1, 2, 0, 2, 0, 2, 2, 1, 1, 2, 0, 0]

def initial : Field := colouring inc Finset.univ initialAssignment (by decide +kernel)

/-- All cut-open face boundaries; port edges are included at the hole. -/
def faceEdges : Fin 17 → Finset Edge := ![{0, 1, 3, 22, 23, 24}, {1, 2, 5, 6, 8, 9, 18, 19, 20, 21, 30, 31, 33, 34, 51, 52, 53, 54, 55, 56}, {0, 2, 4, 33, 34}, {3, 4, 25, 30, 32, 43}, {6, 7, 31, 32, 42, 44}, {5, 7, 8, 10, 41, 46}, {9, 10, 12, 13, 20, 36}, {11, 12, 14, 16, 18}, {11, 13, 15, 27, 35}, {14, 15, 17, 23, 26, 28}, {16, 17, 19, 21, 22}, {24, 25, 28, 29, 40, 50}, {26, 27, 29, 37, 38}, {35, 36, 37, 39, 41, 47}, {38, 39, 40, 48, 49}, {42, 43, 45, 49, 50}, {44, 45, 46, 47, 48}]

private def channelData : Fin 3 → Fin 3 → List Edge := ![![[53, 6, 7, 44, 45, 49, 40, 38, 39, 47, 41, 36, 35, 27, 26, 28, 23, 22, 1, 0, 3, 25, 43, 32, 30, 33, 34, 55], [52, 8, 9, 20, 12, 11, 14, 16, 19, 56], []], ![[54, 33, 4, 0, 2, 55], [5, 6, 31, 32, 42, 44, 46, 47, 48, 49, 50, 25, 24, 28, 29, 38, 37, 27, 15, 11, 13, 36, 10, 8], [51, 20, 18, 16, 17, 22, 21, 56]], ![[53, 31, 30, 4, 3, 24, 23, 17, 14, 15, 26, 29, 40, 50, 43, 42, 45, 48, 39, 37, 35, 13, 12, 18, 19, 21, 1, 2, 34, 54], [51, 9, 10, 41, 46, 7, 5, 52], []]]

private def pairIndex (r s : Fin 3) : Fin 3 :=
  if (r = 0 ∨ s = 0) ∧ (r = 1 ∨ s = 1) then 0
  else if (r = 0 ∨ s = 0) ∧ (r = 2 ∨ s = 2) then 1 else 2

private def channel (r s : Fin 3) (i : Fin 3) : List Edge :=
  channelData (pairIndex r s) i

private theorem channels_connected : ∀ r s i, r ≠ s →
    (channel r s i).IsChain (IncidenceKempeSwitch.graph inc Finset.univ).Adj := by
  decide +kernel

private theorem channels_active : ∀ r s i, r ≠ s →
    ∀ e ∈ channel r s i, initial e = r ∨ initial e = s := by
  decide +kernel

private theorem channels_closed : ∀ r s i, r ≠ s →
    ∀ e ∈ channel r s i, ∀ f,
      (IncidenceKempeSwitch.graph inc Finset.univ).Adj e f →
      (initial f = r ∨ initial f = s) → f ∈ channel r s i := by
  unfold IncidenceKempeSwitch.graph
  decide +kernel

private theorem channels_complete : ∀ r s e, r ≠ s →
    (initial e = r ∨ initial e = s) → ∃ i, e ∈ channel r s i := by
  decide +kernel

private theorem channels_escape_faces : ∀ r s i face, r ≠ s →
    channel r s i ≠ [] → ∃ e ∈ channel r s i, e ∉ faceEdges face := by
  decide +kernel

/-- This quantifies over actual maximal current components, not a prescribed
local path or an independently supplied partner matching. -/
theorem initial_no_facial_component (r s : Fin 3) (pair : r ≠ s)
    (K : (initial.bicoloredSubgraph r s).ConnectedComponent) (face : Fin 17) :
    ¬ (∀ e ∈ initial.kempeComponentSet r s K, e ∈ faceEdges face) := by
  intro inside
  obtain ⟨x,hx,rfl⟩ := initial.exists_eq_mk_of_kempeComponent K
  obtain ⟨i,member⟩ := channels_complete r s x pair hx
  have nonempty : channel r s i ≠ [] := by
    intro empty
    rw [empty] at member
    simp at member
  obtain ⟨e,he,outside⟩ := channels_escape_faces r s i face pair nonempty
  apply outside
  apply inside e
  exact (initial.kempe_component_iff_mem_chain r s _ (channel r s i)
    (channels_connected r s i pair) (channels_active r s i pair)
    (channels_closed r s i pair) member (initial.mem_kempeComponentSet_self hx) e).mpr he

/-- A legal component switch confined to one actual cut-open face. -/
def FacialStep (C D : Field) : Prop :=
  ∃ r s, ∃ (K : (C.bicoloredSubgraph r s).ConnectedComponent) (face : Fin 17),
    (∀ e ∈ C.kempeComponentSet r s K, e ∈ faceEdges face) ∧
      D = C.swapOnKempeComponent r s K

theorem facial_step_from_initial {D : Field} (step : FacialStep initial D) : D = initial := by
  obtain ⟨r,s,K,face,inside,changed⟩ := step
  by_cases same : r = s
  · subst s
    simpa [initial.swapOnKempeComponent_self] using changed
  · exact (initial_no_facial_component r s same K face inside).elim

theorem facial_history_stays {D : Field}
    (history : Relation.ReflTransGen FacialStep initial D) : D = initial := by
  induction history with
  | refl => rfl
  | tail _ step ih =>
      rw [ih] at step
      exact facial_step_from_initial step

theorem initial_extends_path : OldExtension (word initial) ![colour 1, colour 2, colour 0] := by decide +kernel

private theorem initial_no_seeds : ∀ s z : Color,
    ¬ NewExtension (word initial) (seedEdges (word initial) s z) := by decide +kernel

theorem initial_no_rim (x : Fin 9 → Color) : ¬ NewExtension (word initial) x := by
  intro extension
  have seeded := extension
  rw [extension_seed extension] at seeded
  exact initial_no_seeds _ _ seeded

theorem initial_not_ready : ¬ L0RimCoclosure.Ready (word initial) := by
  rintro (⟨x,extension⟩ | ⟨pair,reversed,kind,same⟩)
  · exact initial_no_rim x extension
  · have old := initial_extends_path
    rw [same] at old
    exact L0RimCoclosure.pattern_not_old pair reversed kind _ old

theorem no_facial_history_finishes {D : Field}
    (history : Relation.ReflTransGen FacialStep initial D) :
    ¬ L0RimCoclosure.Ready (word D) := by
  rw [facial_history_stays history]
  exact initial_not_ready

def afterFirstAssignment : Edge → Fin 3 := ![2, 1, 0, 1, 0, 2, 0, 1, 0, 1, 2, 0, 1, 2, 1, 2, 0, 2, 2, 1, 0, 2, 0, 1, 2, 0, 1, 0, 0, 2, 1, 2, 0, 2, 1, 1, 0, 2, 0, 1, 1, 1, 2, 1, 0, 1, 2, 0, 2, 0, 2, 2, 1, 1, 0, 2, 0]
def afterFirst : Field := colouring inc Finset.univ afterFirstAssignment (by decide +kernel)
def afterSecondAssignment : Edge → Fin 3 := ![2, 1, 0, 1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 2, 1, 2, 0, 2, 2, 1, 0, 2, 0, 1, 2, 0, 1, 0, 0, 2, 1, 2, 0, 2, 1, 1, 0, 2, 0, 1, 1, 2, 2, 1, 0, 1, 1, 0, 2, 0, 2, 1, 2, 1, 0, 2, 0]
def afterSecond : Field := colouring inc Finset.univ afterSecondAssignment (by decide +kernel)

def firstComponent : (initial.bicoloredSubgraph 0 2).ConnectedComponent :=
  (initial.bicoloredSubgraph 0 2).connectedComponentMk ⟨54, Or.inr rfl⟩
def secondComponent : (afterFirst.bicoloredSubgraph 1 2).ConnectedComponent :=
  (afterFirst.bicoloredSubgraph 1 2).connectedComponentMk ⟨51, Or.inr rfl⟩

theorem first_is_actual : afterFirst = initial.swapOnKempeComponent 0 2 firstComponent := by
  apply DFunLike.ext
  intro e
  rw [initial.swap_apply_of_chain 0 2 firstComponent [54, 33, 4, 0, 2, 55]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (54 : Edge) ∈ [54, 33, 4, 0, 2, 55])
    (initial.mem_kempeComponentSet_self (Or.inr rfl)) e]
  revert e
  decide +kernel

theorem second_is_actual : afterSecond = afterFirst.swapOnKempeComponent 1 2 secondComponent := by
  apply DFunLike.ext
  intro e
  rw [afterFirst.swap_apply_of_chain 1 2 secondComponent [51, 9, 10, 41, 46, 7, 5, 52]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel : (51 : Edge) ∈ [51, 9, 10, 41, 46, 7, 5, 52])
    (afterFirst.mem_kempeComponentSet_self (Or.inr rfl)) e]
  revert e
  decide +kernel

theorem unrestricted_history :
    Relation.ReflTransGen (IncidenceKempeSwitch.graph inc Finset.univ).KempeStep initial afterSecond := by
  have first : (IncidenceKempeSwitch.graph inc Finset.univ).KempeStep initial afterFirst :=
    ⟨0,2,firstComponent,first_is_actual⟩
  have second : (IncidenceKempeSwitch.graph inc Finset.univ).KempeStep afterFirst afterSecond :=
    ⟨1,2,secondComponent,second_is_actual⟩
  exact (Relation.ReflTransGen.single first).tail second

theorem terminal_extension : NewExtension (word afterSecond) ![colour 0, colour 1, colour 0, colour 2, colour 1, colour 0, colour 1, colour 2, colour 2] := by decide +kernel

theorem literal_rim_reconstruction : Nonempty (Col expanded (word afterSecond)) :=
  L0RimCoclosure.literal_rim terminal_extension

end Mettapedia.GraphTheory.FourColor.L0FacialHistoryObstruction
