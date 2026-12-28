import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseCount

/-!
# Inversion budget left by independent mandatory outputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {F G : Pool X} {u v : X → ℕ}

variable {d l : ℕ} {x y : X} {e : Y → X}

variable {P : Pool Y}

/-- A sequence of forced drops. The witnessing output may change
at each step, and the endpoints need not be consecutive states. -/
inductive Falls (S F : Pool X) : X → X → ℕ → Prop
  | start (x : X) : Falls S F x x 0
  | next {x y z : X} {a : ℕ} (p : Falls S F x y a) (h : Seen S y z)
      (g : ¬ Seen F y z) : Falls S F x z (a+1)

theorem Falls.rise (p : Falls S F x y a)
    (h : ∀ ⦃x y⦄, Seen S x y → u x ≤ u y ∧ (u x = u y → Seen F x y)) :
    u x + a ≤ u y := by
  induction p with
  | start => exact le_rfl
  | next _ he hg ih =>
    have hh := lt_of_le_of_ne (h he).1 (fun e => hg ((h he).2 e))
    rw [← Nat.add_assoc]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hh)

/-- The points of the projected computation need not be comparable.
Their own preceding and following drops constrain the common interval. -/
theorem squeeze (h : Joint S F k s) (hp : Projects S P e)
    (hl : ∀ z, ∃ x, Falls S F x (e z) a)
    (hr : ∀ z, ∃ y, Falls S F (e z) y b)
    (ht : 2^k ≤ jump d a + b) :
    ∃ n j, n ≤ s ∧ j ≤ n ∧ Joint P (pull e F) d j ∧ Tracks e (start S) F n j := by
  obtain ⟨u,T,n,hu,hf,hn,hm,hg⟩ := joint_trace h
  have hlo (z) : a ≤ u (e z) := by
    obtain ⟨x,hx⟩ := hl z
    have := hx.rise hm
    omega
  have hhi (z) : u (e z) ≤ jump d a - 1 := by
    obtain ⟨y,hy⟩ := hr z
    have := hy.rise hm
    have := hu y
    omega
  have hj : 0 < jump d a := by
    cases d with
    | zero => simp
    | succ d =>
      exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (by decide) _)
  obtain ⟨i,j,z,he,hz,hb⟩ := fits (S := start S) hlo hhi (by omega : ¬ jump d a ≤ jump d a - 1)
  have hc := hg _ _ _ _ _ hz hb
  rw [he] at hc
  obtain ⟨j,h₁,h₂,h₃⟩ := project_all hc hf hp
  exact ⟨n,j,hn,h₁,h₂,h₃⟩

theorem jump_start (d : ℕ) : jump d 0 = 2^d := by
  cases d with
  | zero => decide
  | succ d => simp [jump,pow_succ,mul_comm]

theorem reserve (h : Joint S F k s) (hp : Projects S P e)
    (hr : ∀ z, ∃ y, Falls S F (e z) y b) (ht : 2^k ≤ 2^d + b) :
    Joint P (pull e F) d s := by
  rw [← jump_start d] at ht
  obtain ⟨n,j,hn,hj,⟨i,l,V,hi,hl,hv,he⟩,_⟩ :=
    squeeze h hp (fun z => ⟨_,.start _⟩) hr ht
  exact ⟨i,l,V,hi,hl.trans (hj.trans hn),hv,he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
