import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadGram

/-!
# The intersection budget for the core and the dispersed remainder
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable {P Q : Finset I × Finset J} {L : Finset (Finset I × Finset J)}


variable [Fintype J]

theorem Packed.load_bound (h : Packed G Z r p n d L) (hw : ∀ x, degree G Z x ≤ u) :
    ∑ P ∈ L, ∑ Q ∈ L, overlap P.1 Q.1 Z Z ≤ Fintype.card J * u^2 := by
  rw [gram L (fun _ => Z)]
  have he (x : J) : loads L (fun _ => Z) x ≤ u := by
    unfold loads
    simp_rw [degree_eq]
    exact (h.budget (fun i => entry (Z i) x)).trans ((degree_eq _ _ _).symm.le.trans (hw x))
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) fun x _ => Nat.pow_le_pow_left (he x) 2

theorem Packed.total (h : Packed G Z (p*rate t) p n d L) (ht : Fintype.card J < 2^t)
    (hp : 0 < p) (hz : Meeting G Z) (hw : ∀ x, degree G Z x ≤ u) :
    (p-1)*mass L^2 + p *
      (∑ P ∈ L, ∑ Q ∈ L, overlap P.1 Q.1 (outside Z P.2) (outside Z Q.2)) ≤
      p * (Fintype.card J * u^2) := by
  have he := sum_le_sum (s := L) fun P hP => sum_le_sum (s := L) fun Q hQ =>
    paid ht hp hz (h.block P hP) (h.block Q hQ)
  apply le_trans _ (Nat.mul_le_mul_left p (h.load_bound hw))
  simpa only [mass,sq,sum_add_distrib,← mul_sum,← sum_mul] using he

theorem Packed.quadratic (h : Packed G Z (p*rate t) p n d L) (ht : Fintype.card J < 2^t)
    (hp : 0 < p) (hz : Meeting G Z) (hw : ∀ x, degree G Z x ≤ u) :
    (p-1)*Fintype.card J * mass L^2 + p * (remaining Z L)^2 ≤
      p * (Fintype.card J * u)^2 := by
  linarith [Nat.mul_le_mul_left (Fintype.card J) (h.total ht hp hz hw),
    Nat.mul_le_mul_left p (remaining_sq Z L)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
