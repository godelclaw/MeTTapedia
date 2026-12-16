import Mettapedia.Combinatorics.WitnessRigidity.LayerAverage

/-!
# A carry in positive characteristic

Lucas's identity separates two digits of a binomial coordinate.
For a block of 2p−1 bits, both directions preserve interpolation.
This replaces p bits by one of p times the weight, keeping p−1
ordinary bits in the same block.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K : Type*} [Field K] {p b n w : ℕ}

theorem regular_small (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (h : n < p) : Regular K n := by
  intro j hj ne
  have hd := (CharP.cast_eq_zero_iff K p _).mp ne
  apply h.not_ge
  rw [← hp.out.dvd_factorial,← Nat.choose_mul_factorial_mul_factorial hj]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

theorem digit_bound (hp : 0 < p) (e : n = p-1 + p*b) {x : ℕ} (h : x ≤ n) :
    x / p < b+1 := by
  rw [Nat.div_lt_iff_lt_mul hp,Nat.mul_comm, Nat.mul_add,Nat.mul_one]
  omega

def digits (hp : 0 < p) (e : n = p-1 + p*b) :
    Fin (n+1) ≃ Fin (p-1+1) × Fin (b+1) where
  toFun x := (⟨x.val%p,by rw [Nat.sub_add_cancel hp]; exact Nat.mod_lt _ hp⟩,
    ⟨x.val/p,digit_bound hp e (Nat.le_of_lt_succ x.isLt)⟩)
  invFun y := ⟨y.1.val + p*y.2.val,by
    have := Nat.mul_le_mul_left p (Nat.le_of_lt_succ y.2.isLt)
    omega⟩
  left_inv x := Fin.ext (Nat.mod_add_div x.val p)
  right_inv y := by
    have lt : y.1.val < p := by omega
    apply Prod.ext <;> apply Fin.ext
    · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt lt)
    exact (Nat.add_mul_div_left _ _ hp).trans (by rw [Nat.div_eq_of_lt lt,zero_add])

theorem regular_digits (p : ℕ) [hp : Fact p.Prime] [CharP K p] (e : n = p-1 + p*b)
    (h : Regular K b) : Regular K n := by
  have pos := hp.out.pos
  have small : p-1 < p := by omega
  intro j hj
  rw [Observation.lucas p,show n%p = p-1 by
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small],
    show n/p = b by rw [e,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt small,zero_add]]
  exact mul_ne_zero (regular_small K p small _ (by have := Nat.mod_lt j pos; omega))
    (h _ (Nat.le_of_lt_succ (digit_bound pos e hj)))

theorem interval_digits (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (w : ℕ) (e : n = p-1 + p*b) :
    Equivalent (interval K w n) (interval K w (p-1) ×ᵂ interval K (w*p) b) := by
  apply Equivalent.reindex (digits hp.out.pos e)
  · intro j
    change w * (j.val%p) + w*p*(j.val/p) = w*j.val
    rw [Nat.mul_assoc,← Nat.mul_add,Nat.mod_add_div]
  intro j t
  exact (Observation.lucas p j.val t.val).symm

theorem cube_digits (p : ℕ) [hp : Fact p.Prime] [CharP K p] (w : ℕ)
    (e : n = p-1 + p*b) (h : Regular K b) :
    Equivalent (cube K w n) (cube K w (p-1) ×ᵂ cube K (w*p) b) := by
  have a := regular_small K p (show p-1 < p by have := hp.out.pos; omega)
  exact ((regular_digits p e h).cube_interval w).trans
    ((interval_digits K p w e).trans ((a.cube_interval w).symm.prod (h.cube_interval _).symm))

theorem carry (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (w : ℕ) :
    Equivalent (cube K w (p-1+p)) (cube K w (p-1) ×ᵂ cube K (w*p) 1) :=
  cube_digits p w (by rw [Nat.mul_one]) (regular_small K p hp.out.one_lt)

theorem carry_one (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ)
    (h : p-1 ≤ n) : Equivalent (cube K w (n+p)) (cube K w n ×ᵂ cube K (w*p) 1) := by
  let a := n - (p-1)
  have he : n = a + (p-1) := (Nat.sub_add_cancel h).symm
  have split := split_eq K w (show n+p = a + (p-1+p) by omega)
  exact split.trans (((Equivalent.refl _).prod (carry K p w)).trans
    ((Equivalent.assoc _ _ _).symm.trans ((split_eq K w he).symm.prod (.refl _))))

theorem carry_many (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ)
    (m : ℕ) (h : 0 < m → p-1 ≤ n) :
    Equivalent (cube K w (n+p*m)) (cube K w n ×ᵂ cube K (w*p) m) := by
  induction m with
  | zero => rw [Nat.mul_zero,Nat.add_zero]; exact (zero_right _ _).symm
  | succ m ih =>
    have hn := h m.succ_pos
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (carry_one K p w (hn.trans (Nat.le_add_right _ _))).trans
      (((ih (fun _ => hn)).prod (.refl _)).trans ((Equivalent.assoc _ _ _).trans
        ((Equivalent.refl _).prod (split_cube K (w*p) m 1).symm)))

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
