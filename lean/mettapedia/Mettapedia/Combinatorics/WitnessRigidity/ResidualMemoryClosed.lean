import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryPrefix

/-!
# Accepting histories generate a closed family of exact tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

def bank (M : Machine I Q) : Set (Test I) :=
  {f | ∃ x t, f = after M x t}

theorem mem_bank (M : Machine I Q) (x : Bits I) (t : ℕ) :
    after M x t ∈ bank M := ⟨x,t,rfl⟩

theorem realized (h : f ∈ bank M) :
    f = (fun _ => False) ∨ ∃ x t, Wins M x ∧ f = after M x t := by
  obtain ⟨x,t,rfl⟩ := h
  by_cases h : ∃ y, after M x t y
  · obtain ⟨y,hy⟩ := h
    exact .inr ⟨pin M x t y,t,hy,(again ..).symm⟩
  exact .inl (funext fun y => propext ⟨fun hy => False.elim (h ⟨y,hy⟩),False.elim⟩)

theorem root_mem (M : Machine I Q) : Wins M ∈ bank M :=
  initial M (fun _ => false) ▸ mem_bank M (fun _ => false) 0

theorem branches (h : M.query (atState M x t) = some i) (he : Essential (after M x t) i)
    (d : Bool) : fixBit (after M x t) i d ∈ bank M := by
  let y := pin M x t (fun _ => d)
  have hy : M.query (atState M y t) = some i := by
    rwa [show atState M y t = _ from (replay ..).2]
  have hv : y i = d := by simp [y,pin,absent he]
  have hf := mem_bank M y (t+1)
  rwa [update_after hy,hv,show after M y t = _ from again ..] at hf

theorem split_exists (hw : accept M (atState M x (t+u))) (hf : ¬Flat (after M x t)) :
    ∃ i, Essential (after M x t) i ∧ ∀ d, fixBit (after M x t) i d ∈ bank M := by
  induction u generalizing t with
  | zero => exact (hf (terminal hw)).elim
  | succ u ih =>
    cases h : M.query (atState M x t) with
    | none =>
      have hs : step M x (atState M x t) = atState M x t := by simp [step,h]
      have he : atState M x (t+u.succ) = atState M x t := by
        unfold atState
        rw [split_run]
        exact Function.iterate_fixed hs _
      exact (hf (terminal (he ▸ hw))).elim
    | some i =>
      by_cases he : Essential (after M x t) i
      · exact ⟨i,he,branches h he⟩
      have ha : after M x (t+1) = after M x t := (update_after h).trans (ignore he _)
      rw [show t+u.succ = t+1+u by omega] at hw
      have := ih (t := t+1) hw (ha ▸ hf)
      rwa [ha] at this

theorem closed (M : Machine I Q) : Closed (bank M) := by
  intro f h hf
  rcases realized h with rfl|⟨x,t,hx,rfl⟩
  · exact (hf fun _ _ h => h).elim
  obtain ⟨u,hu⟩ := (resume M x t).mp hx
  apply split_exists (u := u) _ hf
  unfold atState
  rw [split_run]
  exact hu

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
