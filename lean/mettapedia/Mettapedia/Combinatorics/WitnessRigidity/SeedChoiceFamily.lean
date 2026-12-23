import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceProfile

/-!
# As many candidate histories as input positions at every depth
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical

def leaf (x : Unit → Bool) := x ()

def see (_ : Unit) : Strategy Unit Bool := .ask () (fun b => .stop b)

theorem base : Full leaf := by
  let v (x : Unit → Bool) : ℤ := if x () then 1 else -1
  refine ⟨v,?_,?_⟩
  · intro i x
    cases i
    cases h : x () <;> simp [v,h]
  rw [test,sum_eq_single (fun _ => true)]
  · norm_num [leaf,v]
  · intro x _ hx
    have hh : x () ≠ true := fun he => hx (by funext i; cases i; exact he)
    simp [leaf,hh]
  simp

theorem leaf_profile : Profile leaf see 1 1 := by
  have he (x : Unit → Bool) : total see x = 1 := by simp [total,paid,run,see]
  exact ⟨fun _ _ => rfl,fun x => by simp [he],⟨fun _ => true,rfl,he _⟩,
    ⟨fun _ => false,rfl,he _⟩⟩

theorem family (h : ℕ) :
    ∃ (I W : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype W)
      (f : (I → Bool) → Bool) (p : W → Strategy I Bool),
      Fintype.card I = 2^h ∧ Fintype.card W = 2^h ∧ Full f ∧
        Profile f p (totals h).1 (totals h).2 := by
  induction h with
  | zero =>
    exact ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,leaf,see,
      by simp,by simp,base,leaf_profile⟩
  | succ h ih =>
    obtain ⟨I,W,_,_,_,f,p,hi,hw,hf,hp⟩ := ih
    let _ : Nonempty I := Fintype.card_pos_iff.mp (by rw [hi]; positivity)
    refine ⟨I ⊕ I,Bool × W,inferInstance,inferInstance,inferInstance,nand f f,join p,
      ?_,?_,combine hf hf,grow hp⟩
    · simp [hi,pow_succ,mul_two]
    simp [hw,pow_succ,mul_comm]

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
