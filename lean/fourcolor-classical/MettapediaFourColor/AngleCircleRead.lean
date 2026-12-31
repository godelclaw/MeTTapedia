import MettapediaFourColor.AngleCirclePack

/-!
# Recover a degree word in both directions around the circle
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

/-- The arithmetic needed to remember a degree word is independent of
the test for equality in the discharging bound. -/
structure Regular (x : Word) : Prop where
  lower : 5 ≤ x.1
  upper : x.1 ≤ 10
  letters : ∀ i, Tag (x.2 i)
  period : Function.Periodic x.2 x.1

variable {x : Word}

theorem finite_size {n : ℕ} (f : Index n → ℕ) (h : Allowed f) :
    n ≤ 5 ∧ tops f ≤ if n < 2 then 6 else min 2 (5-n) := by
  match n with
  | 0 =>
    have : tops f ≤ ∑ _ : Fin 5, (1 : ℕ) := Finset.sum_le_sum (fun i _ => by split <;> omega)
    simp at this
    simp; omega
  | 1 =>
    have : tops f ≤ ∑ _ : Fin 6, (1 : ℕ) := Finset.sum_le_sum (fun i _ => by split <;> omega)
    simp at this
    simp; omega
  | 2 => simpa using (show tops f ≤ 2 from h.1)
  | m+3 =>
    have a : m+8 + tops f ≤ 10 := h.1
    split <;> omega

theorem regular (ok : WellFormed x) : Regular x := by
  obtain ⟨k,d,p,t,h⟩ := ok
  have b := (finite_size _ h).1
  refine ⟨by omega,by omega,t,?_⟩
  intro i
  rw [p,p i,d, add_zsmul,natCast_zsmul,copies,Fin.natCast_self,add_zero]

theorem Regular.step (ok : Regular x) : Regular (turnWord x) := by
  refine ⟨ok.lower,ok.upper,shift ok.letters,?_⟩
  intro i
  change x.2 (i+x.1+1) = x.2 (i+1)
  rw [add_right_comm,ok.period]

theorem Regular.unroll (ok : Regular x) : Regular (turnWord.symm x) := by
  refine ⟨ok.lower,ok.upper,fun i => ok.letters (i-1),?_⟩
  intro i
  change x.2 (i+x.1-1) = x.2 (i-1)
  rw [add_sub_right_comm,ok.period]

theorem size_code (ok : Regular x) : size (encode x) = x.1 := by
  have := ok.upper
  unfold size encode
  omega

theorem number_code (ok : Regular x) : number (encode x) = pack x.2 x.1 := by
  have := ok.upper
  unfold number encode
  omega

theorem next_code (ok : Regular x) : next (encode x) = encode (turnWord x) := by
  have p := ok.period 0
  rw [zero_add] at p
  rw [next,size_code ok,number_code ok,rotate_pack ok.letters (by have := ok.lower; omega) p]
  rfl

theorem decode_code (ok : Regular x) : decode (encode x) = x := by
  rw [decode,size_code ok,number_code ok]
  refine Prod.ext rfl (funext fun i => ?_)
  have pos : 0 < (x.1 : ℤ) := by have := ok.lower; omega
  have u := Int.emod_lt_of_pos i pos
  have v := Int.emod_nonneg i (ne_of_gt pos)
  change digit (pack x.2 x.1) _ = _
  rw [at_pos ok.letters _ (by omega), Int.toNat_of_nonneg v]
  have p := ok.period.zsmul (i / x.1) (i % x.1)
  rw [zsmul_eq_mul,Int.cast_id,mul_comm,Int.emod_add_mul_ediv] at p
  exact p.symm

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
