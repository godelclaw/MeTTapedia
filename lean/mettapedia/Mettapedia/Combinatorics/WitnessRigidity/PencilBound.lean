import Mettapedia.Combinatorics.WitnessRigidity.PencilFixed

/-!
# Image lower bounds for affine families over fields of odd characteristic
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Pencil
open scoped Classical
open Finset Module
variable {I S K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]

variable [Fintype I] [DecidableEq I] [Fintype S] [Fintype V] [NeZero (2 : K)]

def sample (a : S → K) (P : (I → K) → Y) (A : (I → K) → (I → V) →ₗ[K] Y)
    (x : Source I S V) := P (a ∘ x.1) + A (a ∘ x.1) x.2

def allowed (a : S → K) (A : (I → K) → (I → V) →ₗ[K] Y) (d : I → V) (i : I) :=
  univ.filter (fun p : S × S => ∃ t, A t d = 0 ∧ a p.1 + a p.2 = 2 * t i)

variable {a : S → K} {A : (I → K) → (I → V) →ₗ[K] Y} {b : ℕ}

def Width (a : S → K) (b : ℕ) :=
  ∀ c : K, c ≠ 0 → #(univ.filter (fun p : S × S => a p.1 + a p.2 = c)) ≤ b

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem allowed_size (g : Supported A) (h : Affine A) (w : Width a b)
    (d : I → V) (i : I) :
    #(allowed a A d i) ≤ if d i = 0 then Fintype.card S ^ 2 else b := by
  split
  · exact (card_le_univ _).trans_eq (by rw [Fintype.card_prod,pow_two])
  next n =>
    by_cases m : ∃ t, A t d = 0
    · obtain ⟨t,z⟩ := m
      have u : t i ≠ 0 := fun l => n (g t d z i l)
      apply le_trans _ (w (2*t i) (mul_ne_zero (NeZero.ne _) u))
      apply card_le_card
      intro p hp
      obtain ⟨s,v,e⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [← fixed g h v z n,e]⟩
    exact (card_eq_zero.mpr (eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨t,z,_⟩ := (mem_filter.mp hp).2
      exact m ⟨t,z⟩)).le.trans (Nat.zero_le _)

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem tally (a : S → K) (P : (I → K) → Y) (h : Affine A) :
    Tally (sample a P A) (fun _ => allowed a A) := by
  intro s t y z u w g f e i
  exact mem_filter.mpr ⟨mem_univ _,middle (a ∘ s) (a ∘ t),repeated h P g f e,
    (congrFun (twice_middle (a ∘ s) (a ∘ t)) i).symm⟩

omit [NeZero (2 : K)] [Fintype S] [Fintype I] [DecidableEq I] [Module K V] in
theorem cost (l b : ℕ) :
    ∑ d : V, (if d = 0 then l else b) = l + (Fintype.card V - 1)*b := by
  rw [← add_sum_erase _ _ (mem_univ 0),ite_eq_left rfl]
  congr 1
  calc
    _ = ∑ _d ∈ univ.erase (0 : V), b := sum_congr rfl fun d hd =>
      ite_eq_right (mem_erase.mp hd).1
    _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,smul_eq_mul]

theorem bound (P : (I → K) → Y) (g : Supported A) (h : Affine A) (w : Width a b) :
    ((Fintype.card S * Fintype.card V) ^ Fintype.card I)^2 ≤
      #(univ.image (sample a P A)) * (Fintype.card V *
        (Fintype.card S ^ 2 + (Fintype.card V - 1)*b)) ^ Fintype.card I := by
  have v := (tally a P h).bound
    (fun _ _ d => if d = 0 then Fintype.card S ^ 2 else b)
    (fun _ d i => allowed_size g h w d i)
  simpa only [cost,sum_const,card_univ,smul_eq_mul,prod_const] using v

end Mettapedia.Combinatorics.WitnessRigidity.Pencil
