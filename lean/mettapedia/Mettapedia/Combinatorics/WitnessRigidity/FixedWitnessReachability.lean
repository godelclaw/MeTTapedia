import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessLimit

/-!
# The price of committing early can change when continuations share one bit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

/-- The neutral choice is false. Changing it costs one on just one input. -/
noncomputable def bit (side v x : Bool) : ℝ := if v ∧ x = side then 1 else 0

def bits : Finset (Bool × Bool) := univ.erase (false,false)

theorem one_bit (side : Bool) :
    Joint (fun _ _ => True) (bit side) false univ 0 := by
  refine ⟨side,trivial,fun v _ _ z _ => ⟨trivial,?_⟩⟩
  cases v <;> cases side <;> cases z <;> simp [gap,bit]

theorem independent :
    Uniform (fun _ _ => True) (tensor (bit true) (bit false)) (false,false) bits 0 := by
  have t := (one_bit true).product (one_bit false)
  obtain ⟨x,_,f⟩ := t
  apply Joint.uniform
  refine ⟨x,trivial,fun v _ _ z _ => ⟨trivial,?_⟩⟩
  simpa using (f v (mem_product.mpr ⟨mem_univ _,mem_univ _⟩)
    ⟨trivial,trivial⟩ z ⟨trivial,trivial⟩).2

noncomputable def shared (v : Bool × Bool) (x : Bool) :=
  tensor (bit true) (bit false) v (x,x)

theorem shared_iff :
    Uniform (fun _ _ => True) shared (false,false) bits ε ↔ 1 ≤ ε := by
  rw [uniform_iff (by exact ⟨false,trivial⟩) (by simp [bits])]
  constructor
  · rintro ⟨x,_,t⟩
    cases x
    · simpa [gap,shared,tensor,bit] using
        (t (true,false) (by simp [bits]) trivial true trivial).2
    simpa [gap,shared,tensor,bit] using
      (t (false,true) (by simp [bits]) trivial false trivial).2
  intro le
  refine Joint.weaken (ε := 1) ⟨true,trivial,?_⟩ le
  rintro ⟨v,j⟩ _ _ z _
  refine ⟨trivial,?_⟩
  cases v <;> cases j <;> cases z <;> norm_num [gap,shared,tensor,bit]

/-- At each continuation exactly one of two rivals works. No amount
of extra money makes either one available everywhere. -/
def splitSupport (v : Option Bool) (x : Bool) := v = none ∨ v = some x

theorem no_price (ε : ℝ) :
    ¬ Uniform splitSupport (fun _ _ => 0) none {some true, some false} ε := by
  intro h
  obtain ⟨v,hv,t⟩ := h (fun _ => 0) (by
    intro x _
    exact ⟨some x,by cases x <;> simp,Or.inr rfl,le_rfl⟩)
  have f := (t false (Or.inl rfl)).1
  have g := (t true (Or.inl rfl)).1
  simp [splitSupport] at f g
  simp at hv
  rcases hv with rfl | rfl <;> simp_all

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
