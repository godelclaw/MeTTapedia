import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesRowWeight

/-!
# The linear dependence of the relative deficit on extra width
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

variable [Fintype I] [Fintype J] {B A : Finset (I ⊕ I × J)}
variable {D' : Finset (Finset (I ⊕ I × J))} {c q : ℕ}

def Universal (a b c r : ℕ) :=
  ∀ (I : Type) (G : Finset (Finset I)), (∀ A ∈ G, A.card ≤ a) →
    ∃ H : Finset (Finset I), Agrees G H b ∧ H.card ≤ r ∧ ∀ E ∈ H, E.card ≤ a+c

theorem uniform_width (hj : Fintype.card J = c+2)
    (hA : A ∈ code J ((univ : Finset I).powersetCard b)) :
    A.card = Fintype.card I + b*(c+1) := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hA
  rw [term_width hj,(mem_powersetCard.mp hs).2]

theorem Universal.lower (hu : Universal a b c r) (hb : 2 ≤ b) (hn : 2*b ≤ n)
    (ha : a = n+b*(c+1)) : n.choose b ≤ r := by
  let G := (univ : Finset (Fin n)).powersetCard b
  let J := Fin (c+2)
  have hc : ArrayCovers G b := uniform_array (by simpa using hn)
  have hj : Fintype.card J = c+2 := Fintype.card_fin _
  have hw : ∀ A ∈ code J G, A.card ≤ a := by
    intro A hA
    rw [uniform_width hj hA,Fintype.card_fin,ha]
  obtain ⟨H,he,hr,hk⟩ := hu _ (code J G) hw
  have hh := capped_rows (k := b) hj hb hc he (by simpa only [Fintype.card_fin,← ha] using hk)
  rw [Fintype.card_fin,Nat.choose_self,mul_one] at hh
  exact hh.trans hr

theorem choose_deletion (n d m k : ℕ) (h : n+d = m+1) :
    (m+1).choose (k+1) ≤ n.choose (k+1) + d*m.choose k := by
  suffices hh : ∀ t ≤ d, (n+t).choose (k+1) ≤ n.choose (k+1) + t*m.choose k by
    simpa only [h] using hh d le_rfl
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht
    have := ih (by omega)
    have hl := Nat.choose_le_choose k (show n+t ≤ m by omega)
    rw [← add_assoc,Nat.choose_succ_succ,add_mul,one_mul]
    simp only [Nat.succ_eq_add_one]
    omega

theorem choose_cost (n d b : ℕ) :
    (n+d)*(n+d).choose b ≤ (n+d)*n.choose b + b*d*(n+d).choose b := by
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · simp
  rcases Nat.eq_zero_or_pos (n+d) with he|hs
  · rw [he]; simp
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [hm,hk]
  have hl := Nat.mul_le_mul_left (m+1) (choose_deletion n d m k hm)
  calc
    _ ≤ _ := hl
    _ = (m+1)*n.choose (k+1) + d*((m+1)*m.choose k) := by ring
    _ = _ := by rw [Nat.add_one_mul_choose_eq]; simp only [Nat.succ_eq_add_one]; ring

theorem Universal.deficit (hu : Universal a b c r) (hb : 2 ≤ b) :
    (a+b)*(a+b).choose b ≤ (a+b)*r + b^2*(c+2)*(a+b).choose b := by
  by_cases hh : 2*b+b*(c+1) ≤ a
  · let n := a-b*(c+1)
    have he : a = n+b*(c+1) := by unfold n; omega
    have hl := hu.lower hb (by unfold n; omega : 2*b ≤ n) he
    have hd := choose_cost n (b*(c+2)) b
    rw [show n+b*(c+2) = a+b by rw [he]; ring,
        show b*(b*(c+2)) = b^2*(c+2) by ring] at hd
    exact hd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)
  have hm : a+b ≤ b^2*(c+2) := by
    have := Nat.mul_le_mul_right (b*(c+2)) hb
    nlinarith
  exact (Nat.mul_le_mul_right _ hm).trans (Nat.le_add_left _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
