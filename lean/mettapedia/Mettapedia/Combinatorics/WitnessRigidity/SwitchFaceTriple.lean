import Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceSharp

/-!
# What can be tested on a single chain with one shared NOT gate?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Preorder X] [OrderBot X] [OrderTop X] {H : X → W → Prop} {S : Finset W}
    {w : W} {n : ℕ}
variable {Z : Type*} [Fintype Z] [LinearOrder Z] {f : Z → X}

/-- The endpoint answers cover every input, possibly with different
answers at different points. -/
def EndsCover (H : X → W → Prop) : Prop :=
  ∀ x, ∃ w, H x w ∧ (H ⊥ w ∨ H ⊤ w)

def TripleTest (H : X → W → Prop) : Prop :=
  ∀ f : Fin 3 → X, Monotone f → Nonempty (Schedule (fun z w => H (f z) w) 2)

def triple (x : X) (i : Fin 3) : X := if i.val = 0 then ⊥ else if i.val = 1 then x else ⊤

theorem triple_mono (x : X) : Monotone (triple x) := by
  intro i j h
  have he : i.val ≤ j.val := h
  unfold triple
  split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega

theorem TripleTest.covers (h : TripleTest H) : EndsCover H := by
  intro x
  obtain ⟨s⟩ := h (triple x) (triple_mono x)
  refine ⟨s.pick 1,s.valid 1,?_⟩
  have h₀ : (0 : Fin 3) ≤ 1 := by decide
  have h₁ : (1 : Fin 3) ≤ 2 := by decide
  by_cases he : s.level 0 = s.level 1
  · left
    rw [← s.agree h₀ he]
    exact s.valid 0
  · right
    have hu := s.rise h₀
    have hv := s.rise h₁
    have hh := s.bound 2
    rw [s.agree h₁ (by omega)]
    exact s.valid 2

def firstRegion (H : X → W → Prop) (x : X) := ∃ w, H ⊥ w ∧ H x w

omit [OrderTop X] in
theorem earlier (hc : ∀ w, Between (fun x => H x w)) {x y : X}
    (h : x ≤ y) (hy : firstRegion H y) : firstRegion H x := by
  obtain ⟨w,hu,hv⟩ := hy
  exact ⟨w,hu,hc w bot_le h hu hv⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
