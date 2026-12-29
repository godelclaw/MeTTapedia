import Mettapedia.Combinatorics.WitnessRigidity.ServiceDual

/-!
# A cyclic choice of three lists and its separation certificate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


def orbit (a b c : Bool) : Fin 3 → Bool :=
  ![!(b && !c),!(c && !a),!(a && !b)]

def high (x : Symbol) := decide (x = 2)

def cyclic (z : Word) := orbit (high (z 0)) (high (z 1)) (high (z 2))

def pureB : Rule 3 := fun _ _ => true

theorem binary : ∀ a b c d e f : Bool, (a ≠ d ∨ b ≠ e ∨ c ≠ f) →
    (a ≠ d ∧ orbit a b c 0 = orbit d e f 0) ∨
    (b ≠ e ∧ orbit a b c 1 = orbit d e f 1) ∨
    (c ≠ f ∧ orbit a b c 2 = orbit d e f 2) := by
  decide

theorem cyclic_separated : Separated cyclic := by
  intro x y he
  by_cases h : high (x 0) ≠ high (y 0) ∨ high (x 1) ≠ high (y 1) ∨ high (x 2) ≠ high (y 2)
  · rcases binary _ _ _ _ _ _ h with ⟨hd,hc⟩|⟨hd,hc⟩|⟨hd,hc⟩
    · exact ⟨0,fun e => hd (congrArg high e),hc⟩
    · exact ⟨1,fun e => hd (congrArg high e),hc⟩
    exact ⟨2,fun e => hd (congrArg high e),hc⟩
  push Not at h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  exact ⟨j,hj,by rw [cyclic,cyclic,h.1,h.2.1,h.2.2]⟩

theorem cyclic_valid : admissible cyclic := (admissible_iff _).mpr cyclic_separated

def triple : Symbol × Symbol × Symbol ≃ Word where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun z := (z 0,z 1,z 2)
  left_inv _ := rfl
  right_inv z := by funext i; fin_cases i <;> rfl

theorem histogram_form (M : Rule 3) (f : ℚ → ℚ) :
    ∑ z, f (load M z) = ∑ x, ∑ y, ∑ z, f (load M (triple (x,y,z))) := by
  rw [← Equiv.sum_comp triple (fun z => f (load M z)),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

def raw (M : Rule 3) (w : Word) :=
  size (kind (M w 0) (w 0)) * size (kind (M w 1) (w 1)) * size (kind (M w 2) (w 2))

theorem load_raw (M : Rule 3) (w : Word) : load M w = (raw M w : ℚ) := by
  simp only [load,picked,Fin.prod_univ_three,raw,size_kind,Nat.cast_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
