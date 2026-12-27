import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionPair

/-!
# The two-coordinate operator recovers both marginals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

namespace Pair

variable [DecidableEq A]

theorem recovery (o i j : A) (s : Finset Bool) (hs : boundary univ s) (a : Bool → A) :
    observe (left o i + right o j) s a = ((Fintype.card A : ℤ) - 1) * observe (point i j) s a := by
  have ha (u v : Law Bool A) : observe (u+v) s a = observe u s a + observe v s a := by
    simp [observe,sum_add_distrib]
  have hb (u v : Law Bool A) : observe (u-v) s a = observe u s a - observe v s a := by
    simp [observe,sum_sub_distrib]
  have he : observe (point j j) s a - observe (point j o) s a =
      observe (point o j) s a - observe (point o o) s a := by
    have hh := rectangle j j o o s hs a
    rw [hb,hb] at hh
    omega
  have hh : ((univ.erase i).card : ℤ) = (Fintype.card A : ℤ) - 1 := by
    rw [card_erase_of_mem (mem_univ i),Nat.cast_sub (card_pos.mpr ⟨i,mem_univ _⟩),
      Nat.cast_one,card_univ]
  rw [ha,left,right,ha,ha,observe_sum,observe_smul,hb (point j j) (point j o),he]
  simp_rw [fun x => rectangle i x o j s hs a]
  rw [sum_const,nsmul_eq_mul,hh,hb,mul_sub]
  rw [sub_mul,sub_mul,sub_mul,one_mul,one_mul,two_mul]
  omega

theorem scaled (o : A) : Scaled (boundary univ) (Fintype.card A - (1 : ℤ)) (coupling o) := by
  refine ⟨?_,fun _ _ => forget o⟩
  intro w s hs a
  apply recover_lift
  intro b
  have e : word (b false) (b true) = b := by funext i; cases i <;> rfl
  simpa only [cell,point,e] using recovery o (b false) (b true) s hs a

end Pair

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
