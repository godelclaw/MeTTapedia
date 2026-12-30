import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionSeparate

/-!
# Four-column orthogonal arrays for simultaneous independent substitutions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
abbrev Four := Fin 4

variable {I J : Type}


structure Table (I : Type) where
  entry : (I × I) → Four → I
  unique : ∀ i j, i ≠ j → Function.Injective fun p => (entry p i, entry p j)

theorem Table.complete [Fintype I] (R : Table I) {i j : Four} (h : i ≠ j) (x y : I) :
    ∃! p, R.entry p i = x ∧ R.entry p j = y := by
  obtain ⟨p,hp⟩ := (Finite.surjective_of_injective (R.unique i j h)) (x,y)
  refine ⟨p,Prod.mk.inj hp,fun q hq => R.unique i j h ?_⟩
  exact (Prod.ext hq.1 hq.2).trans hp.symm

def Table.prod (A : Table I) (B : Table J) : Table (I × J) where
  entry p i := (A.entry (p.1.1,p.2.1) i, B.entry (p.1.2,p.2.2) i)
  unique i j h := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨x,y⟩,⟨z,w⟩⟩ he
    obtain ⟨hi,hj⟩ := Prod.mk.inj he
    have hu : (a,c) = (x,z) := A.unique i j h
      (Prod.ext (Prod.mk.inj hi).1 (Prod.mk.inj hj).1)
    have hv : (b,d) = (y,w) := B.unique i j h
      (Prod.ext (Prod.mk.inj hi).2 (Prod.mk.inj hj).2)
    cases hu
    cases hv
    rfl

def slope (i : Four) : Point := ⟨i.val, Nat.lt_trans i.isLt (by decide : 4 < 35)⟩

theorem differences : ∀ i j : Four, i ≠ j → ∃ z : Point, z*(slope i-slope j) = 1 := by
  decide +kernel

def initial : Table Point where
  entry p i := p.1 + slope i*p.2
  unique i j h := by
    rintro ⟨x,y⟩ ⟨a,b⟩ he
    obtain ⟨hi,hj⟩ := Prod.mk.inj he
    change x + slope i*y = a + slope i*b at hi
    change x + slope j*y = a + slope j*b at hj
    obtain ⟨z,hz⟩ := differences i j h
    have hh : (slope i-slope j)*y = (slope i-slope j)*b := by
      rw [sub_mul,sub_mul,← add_sub_add_left_eq_sub (slope i*y) (slope j*y) x,
        hi,hj,add_sub_add_left_eq_sub]
    have hb : y = b := by
      simpa only [← mul_assoc,hz,one_mul] using congrArg (z * ·) hh
    subst b
    exact Prod.ext (add_right_cancel hi) rfl

def plusFour (x y : Four) : Four := ⟨(x.val ^^^ y.val)%4, Nat.mod_lt _ (by decide)⟩
def rotate : Four → Four
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 1

def fourRow (x y : Four) : Four → Four
  | 0 => x
  | 1 => y
  | 2 => plusFour x y
  | _ => plusFour x (rotate y)

set_option maxHeartbeats 600000 in
theorem orthogonal : ∀ i j : Four, i ≠ j → ∀ a b x y : Four,
    fourRow a b i = fourRow x y i → fourRow a b j = fourRow x y j → a = x ∧ b = y := by
  decide +kernel

def smallTable : Table Four where
  entry p := fourRow p.1 p.2
  unique i j h := by
    rintro ⟨a,b⟩ ⟨x,y⟩ he
    obtain ⟨hi,hj⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := orthogonal i j h a b x y hi hj
    rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
