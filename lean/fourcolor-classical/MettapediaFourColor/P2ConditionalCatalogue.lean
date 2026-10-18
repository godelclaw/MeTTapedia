import MettapediaFourColor.P2ConditionalQuestion
import FourColor.Unavoidability
import FourColor.FourColorTheorem
import FourColor.Present5
import FourColor.Present6
import FourColor.Present7
import FourColor.Present8
import FourColor.Present9
import FourColor.Present10
import FourColor.Present11

/-!
# Conditional catalogue compression by structural quiz recognition

One structural theorem handles every quiz with a recognized adjacent
pentagon pair. The original discharging rules, presentations and all 633
configuration-recognition quizzes remain unchanged. The individual repair
witnesses for the residual list are explicit inputs.

The classical proof and its data are due to Robertson, Sanders, Seymour and
Thomas; the formalization to Gonthier and Werner; the Lean port to Chris Emery.
-/

namespace FourColor.P2ConditionalCatalogue

open Hypermap P2Conditional

set_option maxRecDepth 100000

def retainedIndices : List ℕ :=
  [3, 6, 12, 13, 16, 17, 18, 20, 21, 22, 35, 36, 46, 48,
    49, 54, 57, 58, 60, 63, 72, 73, 74, 75, 77, 82, 83, 84,
    94, 95, 96, 97, 99, 100, 101, 102, 103, 105, 108, 109, 115, 134,
    135, 136, 139, 140, 141, 142, 144, 147, 151, 177, 178, 182, 183, 184,
    185, 186, 188, 189, 191, 196, 197, 199, 209, 210, 217, 218, 221, 222,
    223, 224, 225, 226, 227, 228, 231, 249, 255, 257, 259, 269, 280, 284,
    286, 287, 291, 292, 296, 297, 298, 304, 318, 333, 355, 358, 369, 378,
    379, 380, 381, 393, 396, 398, 400, 453, 454, 457, 463, 464, 466, 468,
    504, 508, 509, 511, 561, 618]

def retained : List Config := retainedIndices.map fun i => theConfigs[i]!

theorem retained_count : retained.length = 118 := by decide +kernel

def quizAt (i : ℕ) : Quiz × Bool :=
  theQuizzes[i]?.getD (⟨.ask0, .ask0⟩, false)

theorem recognized_or_retained :
    (List.range theQuizzes.length).all (fun i =>
      quizCheck (quizAt i).1 || decide (i ∈ retainedIndices)) = true := by
  decide +kernel

theorem classification {cf : Config} (member : cf ∈ theConfigs) :
    quizCheck (cfquiz cf) = true ∨ cf ∈ retained := by
  obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem member
  have length : theQuizzes.length = theConfigs.length := by
    rw [← theQuizzes_eq, List.length_map]
  have covered := List.all_eq_true.mp recognized_or_retained i
    (List.mem_range.mpr (by omega))
  have entry : quizAt i = (cfquiz theConfigs[i], theConfigs[i].sym) := by
    simp [quizAt, ← theQuizzes_eq, List.getElem?_eq_getElem bound]
  rw [entry, Bool.or_eq_true, decide_eq_true_eq] at covered
  rcases covered with yes | kept
  · exact Or.inl yes
  · apply Or.inr
    apply List.mem_map.mpr
    refine ⟨i, kept, ?_⟩
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem bound]

theorem not_fit_theQuizTree (law : P2Law)
    (reducible : ∀ cf ∈ retained, CfReducible cf)
    {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) (x : D) : ¬ G.Fit x theQuizTree := by
  intro fit
  obtain ⟨cf, member, right, reading⟩ := fit_theQuizTree minimal.plain minimal.cubic x fit
  rcases classification member with pair | kept
  · rcases reading with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact quiz_excluded law minimal _ pair y hy
    · exact quiz_excluded law minimal.mirror _ pair y hy
  · rcases reading with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact no_fit_reducible_quiz (reducible cf kept) right minimal y hy
    · exact no_fit_reducible_quiz (reducible cf kept) right minimal.mirror y hy

theorem redpart_sound (law : P2Law)
    (reducible : ∀ cf ∈ retained, CfReducible cf) : RedpartSound theRedpart := by
  intro D _ G minimal x p checked
  exact G.no_fit_redpart minimal.plainCubicPentagonal
    (not_fit_theQuizTree law reducible minimal) checked x

/-- The original complete case split now requires only the explicit residual
repair inputs and the proposed law. Coverage has not been removed. -/
theorem no_minimalCounterExample (law : P2Law)
    (reducible : ∀ cf ∈ retained, CfReducible cf)
    {D : Type} [Finite D] (G : Hypermap D) : ¬ G.MinimalCounterExample :=
  Hypermap.not_minimalCounterExample (redpart_sound law reducible)
    exclude5 exclude6 exclude7 exclude8 exclude9 exclude10 exclude11

theorem fourColorTheorem (law : P2Law)
    (reducible : ∀ cf ∈ retained, CfReducible cf) : FourColorTheorem :=
  fourColorTheorem_of_unavoidability (no_minimalCounterExample law reducible)

end FourColor.P2ConditionalCatalogue
