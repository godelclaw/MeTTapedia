import Mettapedia.Combinatorics.WitnessRigidity.LiftDegree

/-!
# Interpolation on a finite ternary sample

Split off a smallest nonempty level of a reading with s distinct values.
Correcting the interpolant there costs s − 1. The proof uses only the
available readings on the sample, with no vector space assumption on X.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Slice
open Finset Lift Observation
variable {X : Type*} {V : Set (X → F)} {A : Finset X} {d : ℕ}

def Fits (V : Set (X → F)) (A : Finset X) (d : ℕ) :=
  ∀ f : X → F, ∃ g ∈ power V d, ∀ x ∈ A, g x = f x

def level (A : Finset X) (u : X → F) (b : F) := A.filter fun x => u x = b

theorem mem_level {x : X} {u : X → F} {b : F} :
    x ∈ level A u b ↔ x ∈ A ∧ u x = b := by simp [level]

theorem total (A : Finset X) (u : X → F) :
    ∑ i ∈ A.image u, #(level A u i) = #A := by
  unfold level
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  exact fun _ h => mem_image_of_mem u h

theorem smallest {u : X → F} (a : (A.image u).Nonempty) :
    ∃ b ∈ A.image u, #(A.image u) * #(level A u b) ≤ #A := by
  obtain ⟨b,h,e⟩ := exists_min_image (A.image u) (fun i => #(level A u i)) a
  refine ⟨b,h,?_⟩
  simpa only [sum_const,smul_eq_mul,total] using sum_le_sum e

theorem adjust {u : X → F} (v : u ∈ V) {b : F} (hb : b ∈ A.image u)
    {k : ℕ} (slots : k + #(A.image u) ≤ d + 1)
    (base : Fits V (A.filter fun x => u x ≠ b) d) (fix : Fits V (level A u b) k) :
    Fits V A d := by
  intro f
  obtain ⟨g,pg,eg⟩ := base f
  obtain ⟨h,ph,eh⟩ := fix (f-g)
  let B := ((A.image u).erase b).image fun t => t - b
  let l (x : X) := u x - b
  have lp : l ∈ power V 1 := (power V 1).sub_mem (observe v) (constant b)
  have size : k + B.card * 1 ≤ d := by
    have e : B.card ≤ #((A.image u).erase b) := card_image_le
    have := card_erase_add_one hb
    omega
  have corr := power_mono size (multiply ph (exclude_mem_power B lp))
  refine ⟨_,(power V d).add_mem pg corr,fun x hx => ?_⟩
  change g x + h x * exclude B (l x) = f x
  by_cases e : u x = b
  · rw [eh x (mem_level.mpr ⟨hx,e⟩),show l x = 0 by simp [l,e],exclude_zero,mul_one,
      Pi.sub_apply,add_sub_cancel]
  · have m : l x ∈ B := mem_image.mpr ⟨u x,mem_erase.mpr ⟨e,mem_image_of_mem u hx⟩,rfl⟩
    rw [exclude_mem (sub_ne_zero.mpr e) m,mul_zero,add_zero,eg x (mem_filter.mpr ⟨hx,e⟩)]

def Separates (V : Set (X → F)) := ∀ x y, x ≠ y → ∃ u ∈ V, u x ≠ u y

theorem slot {s a n d : ℕ} (pos : 1 ≤ a) (lo : 2 ≤ s) (hi : s ≤ 3)
    (small : s*a ≤ n) (strict : n^2 < 3^(d+1) ∨ (n^2 ≤ 3^(d+1) ∧ (s = 2 ∨ s*a < n))) :
    ∃ k, k + s ≤ d+1 ∧ a^2 < 3^(k+1) := by
  have lt : 3^(s-1) * a^2 < 3^(d+1) := by
    have square := Nat.pow_le_pow_left small 2
    have nz : 0 < a^2 := by positivity
    rw [mul_pow] at square
    interval_cases s
    · norm_num at *
      omega
    · norm_num at *
      rcases strict with t | ⟨t,lt⟩
      · omega
      have g := Nat.pow_lt_pow_left (by omega : 3*a < n) (by decide : 2 ≠ 0)
      rw [mul_pow] at g
      omega
  have t : s-1 < d+1 := by
    by_contra! e
    have le := Nat.pow_le_pow_right (by decide : 0 < 3) e
    exact lt.not_ge (le.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  refine ⟨d+1-s,by omega,?_⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 3^(s-1))
  rwa [← pow_add,show s-1+(d+1-s+1)=d+1 by omega]

theorem cut {u : X → F} (v : u ∈ V) (split : 1 < #(A.image u)) {b : F}
    (hb : b ∈ A.image u) (small : #(A.image u) * #(level A u b) ≤ #A)
    (strict : #A^2 < 3^(d+1) ∨ (#A^2 ≤ 3^(d+1) ∧
      (#(A.image u) = 2 ∨ #(A.image u) * #(level A u b) < #A)))
    (ih : ∀ B ⊂ A, ∀ k, #B^2 < 3^(k+1) → Fits V B k) : Fits V A d := by
  obtain ⟨x,hx,e⟩ := mem_image.mp hb
  have h : 0 < #(level A u b) := card_pos.mpr ⟨x,mem_level.mpr ⟨hx,e⟩⟩
  have t : #(A.image u) ≤ 3 := by simpa [F,ZMod.card] using card_le_univ (A.image u)
  obtain ⟨k,g,l⟩ := slot h split t small strict
  refine adjust v hb g ?_ ?_
  · have sub : (A.filter fun y => u y ≠ b) ⊂ A := filter_ssubset.mpr ⟨x,hx,not_not.mpr e⟩
    exact ih _ sub d ((Nat.pow_lt_pow_left (card_lt_card sub) (by decide : 2 ≠ 0)).trans_le
      (strict.elim (fun q => q.le) And.left))
  · have sub : level A u b ⊂ A := by
      refine filter_ssubset.mpr ?_
      obtain ⟨c,hc,ne⟩ : ∃ c ∈ A.image u, c ≠ b := by
        by_contra! h
        exact split.not_ge (card_le_one.mpr fun i hi j hj => (h i hi).trans (h j hj).symm)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      exact ⟨y,hy,ne⟩
    exact ih _ sub k l

theorem interpolate (sep : Separates V) (size : #A^2 < 3^(d+1)) : Fits V A d := by
  classical
  induction A using Finset.strongInductionOn generalizing d with
  | _ A ih =>
    by_cases h : 1 < #A
    · obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp h
      obtain ⟨u,v,e⟩ := sep x y n
      have g : 1 < #(A.image u) :=
        one_lt_card.mpr ⟨_,mem_image_of_mem u hx,_,mem_image_of_mem u hy,e⟩
      obtain ⟨b,m,l⟩ := smallest (card_pos.mp (by omega : 0 < #(A.image u)))
      exact cut v g m l (.inl size) (fun B sub _ => ih B sub)
    · intro f
      by_cases a : A.Nonempty
      · obtain ⟨x,hx⟩ := a
        exact ⟨_,constant (f x),fun y hy => congrArg f (card_le_one.mp (by omega : #A ≤ 1) _ hx _ hy)⟩
      · exact ⟨_,constant 0,fun x hx => (a ⟨x,hx⟩).elim⟩

end Mettapedia.Combinatorics.WitnessRigidity.Slice
