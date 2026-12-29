import Mettapedia.Combinatorics.WitnessRigidity.ServiceAdaptive

/-!
# Two-site separated masks always admit a sequential implementation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset SpliceMasks
open scoped Classical BigOperators

noncomputable section


variable {Z C : Type*} {M : (Fin 2 → Z) → Fin 2 → C}

def forward (c : C) (f : Z → C) (x : Fin 2 → Z) := ![c, f (x 0)]
def backward (c : C) (f : Z → C) (x : Fin 2 → Z) := ![f (x 1), c]

theorem two_left (h : Separated M) (x y : Fin 2 → Z) (he : x 1 = y 1) :
    M x 0 = M y 0 := by
  by_cases hh : x = y
  · rw [hh]
  obtain ⟨i,hi,hu⟩ := h x y hh
  fin_cases i
  · exact hu
  exact (hi he).elim

theorem two_right (h : Separated M) (x y : Fin 2 → Z) (he : x 0 = y 0) :
    M x 1 = M y 1 := by
  by_cases hh : x = y
  · rw [hh]
  obtain ⟨i,hi,hu⟩ := h x y hh
  fin_cases i
  · exact (hi he).elim
  exact hu

theorem two_cases [Nonempty Z] (h : Separated M) :
    ∃ c f, M = forward c f ∨ M = backward c f := by
  obtain ⟨b⟩ := ‹Nonempty Z›
  let L (a : Z) := M ![b,a] 0
  let R (a : Z) := M ![a,b] 1
  have hl (x : Fin 2 → Z) : M x 0 = L (x 1) := two_left h _ _ rfl
  have hr (x : Fin 2 → Z) : M x 1 = R (x 0) := two_right h _ _ rfl
  by_cases he : ∀ a, L a = L b
  · refine ⟨L b,R,Or.inl ?_⟩
    funext x i
    fin_cases i
    · exact (hl x).trans (he _)
    exact hr x
  push Not at he
  obtain ⟨a,ha⟩ := he
  have hc (z) : R z = R b := by
    have hh : ![z,a] ≠ ![b,b] := fun e => ha (congrArg L (congrFun e 1))
    obtain ⟨i,_,hi⟩ := h _ _ hh
    fin_cases i
    · exact (ha (((hl _).symm.trans hi).trans (hl _))).elim
    exact ((hr _).symm.trans hi).trans (hr _)
  refine ⟨R b,L,Or.inr ?_⟩
  funext x i
  fin_cases i
  · exact hl x
  exact (hr x).trans (hc _)

theorem forward_separated (c : C) (f : Z → C) : Separated (forward c f) := by
  intro x y he
  by_cases h : x 0 = y 0
  · exact ⟨1,fun h' => he (by funext i; fin_cases i; exact h; exact h'),congrArg f h⟩
  exact ⟨0,h,rfl⟩

theorem backward_separated (c : C) (f : Z → C) : Separated (backward c f) := by
  intro x y he
  by_cases h : x 1 = y 1
  · exact ⟨0,fun h' => he (by funext i; fin_cases i; exact h'; exact h),congrArg f h⟩
  exact ⟨1,h,rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
