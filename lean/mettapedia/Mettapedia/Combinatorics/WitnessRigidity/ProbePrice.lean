import Mettapedia.Combinatorics.WitnessRigidity.TwoFaces

/-!
# The cost of a late first disagreement

Each changed fibre consumes a local minimum weight. Each unchanged
fibre still costs one witness on each side. The two charges combine
with the minimum global distance to price individual coefficients.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g h u v : Finset ι → K} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} [DecidableEq K]
variable {a b B : ℕ}

def Affordable (m k b B : ℕ) :=
  2^b * (2^m + 2^(m+k)) ≤ 2^b * B + 2^m

theorem fibre_charge (p : Pivot f Y) (q : Pivot g Y) (hy : y ⊆ Y)
    (v : Vanishes (piece (f-g) Y y) (a+1)) :
    (2^a-1) * (cell (f-g) Y y).card + 2 * 2^a ≤
      2^a * (cell f Y y).card + 2^a * (cell g Y y).card := by
  by_cases z : (cell (f-g) Y y).card = 0
  · have := Nat.mul_le_mul_left (2^a) (card_pos.mpr (p.nonempty hy))
    have := Nat.mul_le_mul_left (2^a) (card_pos.mpr (q.nonempty hy))
    rw [z,mul_zero]
    omega
  have n : 0 < weight (piece (f-g) Y y) := by rw [piece_weight]; omega
  have w := v.minimum n
  rw [piece_weight,pow_succ'] at w
  have h := diff_le (piece f Y y) (piece g Y y)
  rw [← show piece (f-g) Y y = piece f Y y - piece g Y y by
    funext x; by_cases e : x ∩ Y = y <;> simp [piece,e],piece_weight,piece_weight,piece_weight] at h
  have b := Nat.mul_le_mul_left (2^a) h
  rw [mul_add] at b
  rw [Nat.sub_mul,one_mul]
  have := Nat.mul_le_mul_right (cell (f-g) Y y).card (Nat.one_le_pow a 2 (by decide))
  omega

theorem total_charge (p : Pivot f Y) (q : Pivot g Y)
    (v : ∀ y ⊆ Y, Vanishes (piece (f-g) Y y) (a+1)) :
    (2^a-1) * weight (f-g) + 2 * 2^a * 2^Y.card ≤ 2^a * (weight f + weight g) := by
  have h := sum_le_sum (s := Y.powerset)
    (fun y hy => fibre_charge p q (mem_powerset.mp hy) (v y (mem_powerset.mp hy)))
  rw [sum_add_distrib,sum_add_distrib,sum_const_nat (fun _ _ => rfl),card_powerset,
    ← mul_sum,← mul_sum,← mul_sum,sum_cell_card,sum_cell_card,sum_cell_card,← mul_add,
    mul_comm (2^Y.card)] at h
  exact h

theorem Window.price (data : Window Y (k+b) (Y.card+k+2) f g)
    (p : Pivot f Y) (q : Pivot g Y)
    (ord : Vanishes (f-g) (Y.card+k+1)) (ne : f ≠ g)
    (u : weight f + weight g ≤ 2*B) (sm : B < 2^(Y.card+k+1)) :
    Affordable Y.card k b B := by
  have e : Window Y (k+b) (Y.card+k+2) (f-g) 0 := by
    intro T a c
    simpa only [face,Pi.sub_apply,sum_sub_distrib,Pi.zero_apply,sum_const_zero] using
      sub_eq_zero.mpr (data T a c)
  have low : weight (f-g) < 2^(Y.card+k+2) := by
    rw [show Y.card+k+2 = Y.card+k+1+1 by omega,pow_succ']
    have := diff_le f g
    omega
  have v := total_charge p q (fun _ h => e.cell_order low h)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  have w := ord.minimum (weight_pos.mpr ⟨x,by simp [sub_eq_zero,hx]⟩)
  have c := (Nat.add_le_add_right (Nat.mul_le_mul_left (2^(k+b)-1) w)
    (2 * 2^(k+b) * 2^Y.card)).trans (v.trans (Nat.mul_le_mul_left _ u))
  have a : 1 ≤ 2^(k+b) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.sub_mul,one_mul,pow_succ'] at c
  have h := Nat.mul_le_mul_right (2*2^(Y.card+k)) a
  have z : 2^(k+b) * (2*2^(Y.card+k)) + 2*2^(k+b)*2^Y.card ≤
      2^(k+b) * (2*B) + 2*2^(Y.card+k) := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * 2^k by positivity)
  simp only [pow_add] at z ⊢
  linarith

theorem first_change (p : Pivot f Y) (q : Pivot g Y)
    (ord : Vanishes (f-g) (Y.card+k+1)) (ne : f ≠ g)
    (u : weight f + weight g ≤ 2*B) (sm : B < 2^(Y.card+k+1)) :
    ∃ T : Finset ι, T.card = Y.card+k+1 ∧ face f T ∅ ≠ face g T ∅ ∧
      Affordable Y.card k (Y \ T).card B ∧
      Window Y (k+(Y \ T).card) (Y.card+k+2) f g := by
  let L : Finset (Finset ι) := univ.filter fun T =>
    T.card = Y.card+k+1 ∧ face f T ∅ ≠ face g T ∅
  have eq (S) (hs : S.card < Y.card+k+1) : face f S ∅ = face g S ∅ := by
    exact sub_eq_zero.mp (by simpa only [face,Pi.sub_apply,sum_sub_distrib] using ord S hs)
  have ex : L.Nonempty := by
    by_contra n
    have d : Vanishes (f-g) (Y.card+k+2) := by
      intro S hs
      by_cases v : S.card < Y.card+k+1
      · exact ord S v
      have h : face f S ∅ = face g S ∅ := by
        by_contra a
        exact n ⟨S,mem_filter.mpr ⟨mem_univ _,by omega,a⟩⟩
      simpa only [face,Pi.sub_apply,sum_sub_distrib] using sub_eq_zero.mpr h
    apply ne
    apply sub_eq_zero.mp
    apply zero_small d
    rw [show Y.card+k+2 = Y.card+k+1+1 by omega,pow_succ']
    have := diff_le f g
    omega
  obtain ⟨T,ht,least⟩ := exists_min_image L (fun S => (Y \ S).card) ex
  obtain ⟨sz,a⟩ := (mem_filter.mp ht).2
  have w : Window Y (k + (Y \ T).card) (Y.card+k+2) f g := by
    intro S near h
    by_cases v : S.card < Y.card+k+1
    · exact eq S v
    by_contra b
    have z := least S (mem_filter.mpr ⟨mem_univ _,by omega,b⟩)
    have := sizes S Y
    omega
  exact ⟨T,sz,a,w.price p q ord ne u sm,w⟩

omit [DecidableEq K] in
theorem full_rows (df : DegreeLE f D.card) (dg : DegreeLE g D.card)
    (lead : coefficient f D = coefficient g D)
    (read : ∀ T ∈ layers D D.card k, coefficient f T = coefficient g T) :
    Vanishes (twist f - twist g) (Dᶜ.card+k+1) := by
  intro T ht
  by_cases v : T.card < Dᶜ.card
  · have a : DegreeLE f Dᶜᶜ.card := by rwa [compl_compl]
    have b : DegreeLE g Dᶜᶜ.card := by rwa [compl_compl]
    exact (a.on_complement.sub b.on_complement) T v
  have a : coefficient f Tᶜ = coefficient g Tᶜ := by
    by_cases d : Tᶜ = D
    · rwa [d]
    apply read
    have := card_le_univ T
    have := card_le_univ D
    rw [layers_mem]
    rw [card_compl] at v ht ⊢
    exact ⟨d,card_le_card sdiff_subset,by omega,by omega⟩
  rw [coefficient_eq,coefficient_eq] at a
  simpa only [face,Pi.sub_apply,sum_sub_distrib] using
    sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) a)

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
