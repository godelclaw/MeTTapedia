import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessReachability

/-!
# Two reasons a worst continuation may be missing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

noncomputable def rising (w : Option Bool) (x : ℝ) : ℝ := if w = some true then x else 0

def rivals : Finset (Option Bool) := {some true, some false}

theorem can_adapt :
    Adaptive (fun _ _ => True) rising none rivals (fun _ => 0) := by
  intro x _
  exact ⟨some false,by simp [rivals],trivial,by simp [rising]⟩

theorem unbounded :
    Uniform (fun _ _ => True) rising none rivals 0 ∧
      ∀ ε : ℝ, ¬ Joint (fun _ _ => True) rising none rivals ε := by
  constructor
  · intro u h
    obtain ⟨v,hv,_,l⟩ := h (u none - u (some true) + 1) trivial
    simp [rivals] at hv
    rcases hv with rfl | rfl
    · simp [rising] at l
      linarith
    refine ⟨some false,by simp [rivals],fun z _ => ⟨trivial,?_⟩⟩
    simpa [rising] using l
  rintro ε ⟨x,_,t⟩
  have wrong := (t (some true) (by simp [rivals]) trivial (x+ε+1) trivial).2
  simp [gap,rising] at wrong
  norm_num at wrong

noncomputable def openInterval (v : Bool) (x : Set.Ioo (0 : ℝ) 1) :=
  if v then (x : ℝ) else 0

theorem bounded :
    Uniform (fun _ _ => True) openInterval false {true} 0 ∧
      ¬ Joint (fun _ _ => True) openInterval false {true} 0 := by
  constructor
  · intro u h
    refine ⟨true,mem_singleton_self _,fun z _ => ?_⟩
    obtain ⟨v,hv,r,l⟩ := h z trivial
    obtain rfl := mem_singleton.mp hv
    exact ⟨r,by simpa using l⟩
  rintro ⟨x,_,t⟩
  obtain ⟨z,l,b⟩ := exists_between x.property.2
  have no := (t true (mem_singleton_self _) trivial ⟨z,x.property.1.trans l,b⟩ trivial).2
  simp [gap,openInterval] at no
  exact l.not_ge no

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
