import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionWindow

/-!
# Every column independently carries a response bit in an optimal covering array
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {i j x y z : Site} {T : Block} {b : Bool} {c : Site → Bool}


def Table.linear {n : ℕ} [NeZero n] (s : Four → Fin n)
    (hu : ∀ i j, i ≠ j → ∃ z, z*(s i-s j) = 1) : Table (Fin n) where
  entry p i := p.1 + s i*p.2
  unique i j h := by
    rintro ⟨x,y⟩ ⟨a,b⟩ he
    obtain ⟨hi,hj⟩ := Prod.mk.inj he
    change x + s i*y = a + s i*b at hi
    change x + s j*y = a + s j*b at hj
    obtain ⟨z,hz⟩ := hu i j h
    have hh : (s i-s j)*y = (s i-s j)*b := by
      rw [sub_mul,sub_mul,← add_sub_add_left_eq_sub (s i*y) (s j*y) x,
        hi,hj,add_sub_add_left_eq_sub]
    have hb : y = b := by
      simpa only [← mul_assoc,hz,one_mul] using congrArg (z * ·) hh
    subst b
    exact Prod.ext (add_right_cancel hi) rfl

def step (i : Four) : Site := ⟨i.val, Nat.lt_trans i.isLt (by decide : 4 < 71)⟩

theorem units : ∀ i j : Four, i ≠ j → ∃ z : Site, z*(step i-step j) = 1 := by
  decide +kernel

def grid : Family Site Site where
  table := Table.linear step units
  first i := i+ -1
  second i := i+1
  label := id
  onto := Function.surjective_id
  weight := 24
  tests := switched
  valid c := independent c

theorem cube (r : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (C : Family I I),
      Fintype.card I = 71*4^r ∧ C.label = id := by
  induction r with
  | zero => exact ⟨Site,inferInstance,grid,by simp,rfl⟩
  | succ r ih =>
    obtain ⟨I,_,C,hc,hl⟩ := ih
    refine ⟨Four × I,inferInstance,C.four,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_fin,hc,pow_succ]
      ring
    funext p
    change (p.1,C.label p.2) = p
    rw [hl]
    rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
