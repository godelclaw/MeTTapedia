import Mettapedia.Combinatorics.WitnessRigidity.LiftPairBound

/-!
# An affine baseline forces a large witness alphabet

The argument uses a mask containing all variable sites. An affine
baseline on a subspace suffices if those sites freely parametrize
the subspace. At any fixed displacement from that baseline the equations
remain affine along lines. Two different sign assignments would force
a forbidden zero at their third point.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I S J X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {q : X → Y}

theorem third (p r : X) : p + ((r-p)+(r-p)) = -(p+r) := by
  rw [twice]
  calc
    _ = p+p-r := by abel
    _ = _ := by rw [twice]; abel

omit [Module F Y] in
theorem Quadratic.shift_line (h : Quadratic q) (p r v : X)
    (a : q p = 0) (b : q r = 0) (c : q (-(p+r)) = 0)
    (s : q (p+v) = 0) (t : q (r+v) = 0) :
    q (-(p+r)+v) = 0 := by
  rw [increment c,← third,h,h]
  rw [increment a] at s
  rw [increment b] at t
  have eq : polar q v (r-p) = 0 := by
    have d := h v p (r-p)
    rw [add_sub_cancel,t,s] at d
    exact (add_left_cancel (d.symm.trans (add_zero _).symm))
  rw [eq,s,add_zero,add_zero]

def digits (a : S → Bool) : Vec S := fun i => if a i then 1 else -1

theorem digits_ne (a : S → Bool) (i : S) : digits a i ≠ 0 := by
  unfold digits; split <;> simp

theorem digits_cancel {a b : S → Bool} {i : S} (ne : a i ≠ b i) :
    digits a i + digits b i = 0 := by
  unfold digits
  cases h : a i <;> cases g : b i <;> simp_all

variable [Fintype S] [Fintype Z] {Q : Point I Z → Y}

omit [Module F Y] in
theorem sign_bound (quad : Quadratic Q) (proj : Exact Q)
    (site : S → I) (x : Vec S → Vec I) (h : Vec S → Z)
    (mask : Vec I) (hit : ∀ i, mask (site i) ≠ 0)
    (yes : ∀ a, Valid (x (digits a)) mask)
    (coord : ∀ t i, x t (site i) = t i)
    (base : ∀ t, Q (x t,0,h t) = 0)
    (line : ∀ t u, Q (-(x t + x u),0,-(h t + h u)) = 0) :
    2^Fintype.card S ≤ Fintype.card Z := by
  classical
  choose z sol using fun a => (proj _ _).mpr (yes a)
  let d (a) := z a - h (digits a)
  have read (a) : Q ((x (digits a),0,h (digits a)) + (0,mask,d a)) = 0 := by
    simpa [d,Prod.mk_add_mk] using sol a
  have inj : Function.Injective d := by
    intro a b eq
    have r := read b
    rw [← eq] at r
    have mid : Q (-((x (digits a),0,h (digits a)) + (x (digits b),0,h (digits b)))) = 0 := by
      simpa [Prod.mk_add_mk,Prod.neg_mk] using line (digits a) (digits b)
    have ok := quad.shift_line _ _ _ (base _) (base _) mid (read a) r
    have v : Valid (-(x (digits a)+x (digits b))) mask := by
      apply (proj ..).mp
      refine ⟨-(h (digits a)+h (digits b)) + d a,?_⟩
      simpa [Prod.mk_add_mk,Prod.neg_mk] using ok
    ext i
    by_contra ne
    exact hit i (v _ (by simp [coord,digits_cancel ne]))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective d inj

omit [Module F Y] in
theorem baseline [Fintype I] (quad : Quadratic Q) (proj : Exact Q)
    (h : Vec I → Z) (base : ∀ t, Q (t,0,h t) = 0)
    (affine : ∀ t u, h (-(t+u)) = -(h t + h u)) :
    2^Fintype.card I ≤ Fintype.card Z := by
  apply sign_bound quad proj id id h 1 (by simp) _ (by simp) base
  · intro t u
    rw [← affine]
    exact base _
  intro a i z
  exact False.elim (digits_ne a i z)

theorem half_impossible {m k : ℕ} (hm : 0 < m) (hi : 2^m ≤ 3^k) : m < 2*k := by
  by_contra! h
  have t := Nat.pow_le_pow_right (by decide : 0 < 3) h
  have lt := Nat.pow_lt_pow_left (by decide : 3 < 4) hm.ne'
  have e : 4^m ≤ 3^(2*k) := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul,mul_comm 2 m,pow_mul,mul_comm 2 k,pow_mul]
    exact Nat.pow_le_pow_left hi _
  exact lt.not_ge (e.trans t)

omit [Module F Y] in
theorem baseline_bound [Fintype I] [Fintype J] [Nonempty I] {q : Point I (Vec J) → Y}
    (quad : Quadratic q) (proj : Exact q) (h : Vec I → Vec J) (base : ∀ t, q (t,0,h t) = 0)
    (affine : ∀ t u, h (-(t+u)) = -(h t + h u)) :
    Fintype.card I < 2*Fintype.card J := by
  classical
  apply half_impossible Fintype.card_pos
  simpa [Vec,Fintype.card_fun,ZMod.card] using baseline quad proj h base affine

end Mettapedia.Combinatorics.WitnessRigidity.Lift
