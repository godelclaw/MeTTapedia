import Mettapedia.Combinatorics.WitnessRigidity.PencilPairs

/-!
# Small alphabets on an affine set
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]

def Closed (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V] (R : Finset V) :=
  ∀ x ∈ R, ∀ a ∈ R, ∀ b ∈ R, ∀ c : K, x + c • (a-b) ∈ R

variable [DecidableEq K] {R S : Finset V} {a b : V} {p : V →ₗ[K] K}

theorem slice (g : Closed K R) (u : a ∈ R) (v : b ∈ R) (e : p a ≠ p b) (t : K) :
    #((R.filter fun x => p x = t)) * Fintype.card K ≤ #R := by
  rw [← card_univ,← card_product]
  apply card_le_card_of_injOn (fun x => x.1 + x.2 • (a-b))
  · exact fun x hx => g _ (mem_filter.mp (mem_product.mp hx).1).1 _ u _ v _
  intro x hx y hy d
  have k := congrArg p d
  simp only [map_add,map_smul,map_sub,(mem_filter.mp (mem_product.mp hx).1).2,
    (mem_filter.mp (mem_product.mp hy).1).2,smul_eq_mul] at k
  have w : x.2 = y.2 := mul_right_cancel₀ (sub_ne_zero.mpr e) (add_left_cancel k)
  change x.1 + x.2 • (a-b) = y.1 + y.2 • (a-b) at d
  rw [w] at d
  exact Prod.ext (add_right_cancel d) w

omit [Fintype K] in
theorem Closed.cut (h : Closed K R) (p : V →ₗ[K] K) (t : K) :
    Closed K (R.filter fun x => p x = t) := by
  intro x hx a ha b hb c
  obtain ⟨i,r⟩ := mem_filter.mp hx
  obtain ⟨j,s⟩ := mem_filter.mp ha
  obtain ⟨k,w⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨h x i a j b k c,by rw [map_add,map_smul,map_sub,s,w,r,sub_self,smul_zero,add_zero]⟩

theorem alphabet {l : ℕ} (pos : 0 < l) (n : ℕ) (g : Closed K R)
    (size : #R ≤ Fintype.card K ^ n) (sub : S ⊆ R)
    (read : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ p : V →ₗ[K] K, p a ≠ p b ∧ #(S.image p) ≤ l) :
    #S ≤ l ^ n := by
  induction n generalizing S R with
  | zero => simpa only [pow_zero] using (card_le_card sub).trans size
  | succ n ih =>
    by_cases h : 1 < #S
    · obtain ⟨a,u,b,v,e⟩ := one_lt_card.mp h
      obtain ⟨p,d,r⟩ := read a u b v e
      rw [pow_succ]
      apply le_trans _ (Nat.mul_le_mul_left _ r)
      apply card_le_mul_card_image
      intro t _
      have bound := (slice g (sub u) (sub v) d t).trans size
      rw [pow_succ] at bound
      apply ih (g.cut p t) (Nat.le_of_mul_le_mul_right bound Fintype.card_pos)
        (filter_subset_filter _ sub)
      intro x hx y hy z
      obtain ⟨q,m,w⟩ := read x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z
      exact ⟨q,m,(card_le_card (image_mono _ (filter_subset _ _))).trans w⟩
    exact (le_of_not_gt h).trans (Nat.one_le_pow _ _ pos)

end Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
