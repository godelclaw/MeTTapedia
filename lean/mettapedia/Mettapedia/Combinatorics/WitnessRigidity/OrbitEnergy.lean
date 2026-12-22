import Mettapedia.Combinatorics.WitnessRigidity.OrbitDifference

/-!
# From collisions to kernel mass
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Orbit
open Finset
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]

variable {S : Finset X} {f : X → Y} {H : X → X → Y}

omit [AddCommGroup X] [DecidableEq X] [AddCommGroup Y] in
theorem collision (S : Finset X) (f : X → Y) :
    #S ^ 2 ≤ #(S.image f) * #((S ×ˢ S).filter fun p => f p.1 = f p.2) := by
  let R (y : Y) := S.filter fun x => f x = y
  have t : ∑ y ∈ S.image f, #(R y) = #S := by
    rw [show (∑ y ∈ S.image f, #(R y)) = _ from sum_card_fiberwise_eq_card_filter S _ f,
        filter_true_of_mem (fun x hx => mem_image_of_mem f hx)]
  have u : ∑ y ∈ S.image f, #(R y) ^ 2 ≤
      #((S ×ˢ S).filter fun p => f p.1 = f p.2) := by
    have e (y : Y) : #(R y) ^ 2 = #(R y ×ˢ R y) := by rw [card_product,pow_two]
    simp_rw [e]
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p => p.2) ?_ ?_
    · rintro ⟨y,p⟩ a
      obtain ⟨i,j⟩ := mem_product.mp (mem_sigma.mp a).2
      obtain ⟨s,l⟩ := mem_filter.mp i
      obtain ⟨r,k⟩ := mem_filter.mp j
      exact mem_filter.mpr ⟨mem_product.mpr ⟨s,r⟩,l.trans k.symm⟩
    · rintro ⟨y,p⟩ a ⟨z,q⟩ b r
      change p = q at r
      subst q
      have i := (mem_filter.mp (mem_product.mp (mem_sigma.mp a).2).1).2
      have j := (mem_filter.mp (mem_product.mp (mem_sigma.mp b).2).1).2
      have eq : y = z := i.symm.trans j
      rw [eq]
  have sq := sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ => 1) (fun y => #(R y))
  simp only [one_mul,t,one_pow,sum_const,smul_eq_mul,mul_one] at sq
  exact sq.trans (Nat.mul_le_mul_left _ u)

omit [DecidableEq X] in
theorem Regular.energy (h : Regular f H) (s : GroupSet S) :
    #S ^ 2 ≤ #(S.image f) * mass H S :=
  (collision S f).trans (Nat.mul_le_mul_left _ (h.pairs s))

omit [DecidableEq X] in
theorem Regular.odd_bound (h : Regular f H) (s : GroupSet S) : #S ≤ #(S.image f) ^ 2 := by
  rw [pow_two,← card_product]
  apply card_le_card_of_injOn (fun x => (f x,f (-x)))
  · intro x a
    exact mem_product.mpr ⟨mem_image_of_mem f a,mem_image_of_mem f (s.neg a)⟩
  intro x _ y _ e
  exact h.odd (congrArg (fun p : Y × Y => p.1-p.2) e)

omit [DecidableEq X] in
theorem Regular.pack (h : Regular f H) (s : GroupSet S) :
    (∑ x ∈ S, #((ker H S x).image f)) ≤ #(S.image f) ^ 2 := by
  rw [← card_sigma,pow_two,← card_product]
  let g (p : Σ _ : X, Y) := (f p.1+p.2-f 0,f (-p.1)+p.2-f 0)
  apply card_le_card_of_injOn g
  · rintro ⟨x,u⟩ a
    obtain ⟨i,q⟩ := mem_sigma.mp a
    obtain ⟨y,l,rfl⟩ := mem_image.mp q
    obtain ⟨j,e⟩ := mem_filter.mp l
    have v : H (-x) y = 0 := by rw [h.symm,h.neg,h.symm,e,neg_zero]
    apply mem_product.mpr
    exact ⟨mem_image.mpr ⟨x+y,s.add i j,by simp [g,h.add,e]⟩,
      mem_image.mpr ⟨-x+y,s.add (s.neg i) j,by simp [g,h.add,v]⟩⟩
  · rintro ⟨x,u⟩ _ ⟨y,v⟩ _ e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    dsimp only at p q
    have t : x = y := h.odd (by
      dsimp only
      linear_combination (norm := abel) p - q)
    subst y
    have : u = v := add_left_cancel (sub_left_inj.mp p)
    rw [this]

end Mettapedia.Combinatorics.WitnessRigidity.Orbit
