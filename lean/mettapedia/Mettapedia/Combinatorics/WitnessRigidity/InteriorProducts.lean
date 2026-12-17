import Mettapedia.Combinatorics.WitnessRigidity.InteriorLocal

/-!
# A vanishing restriction propagates to a two-bit label

The product with a localized affine reading projects to an order-two
table supported on four possible labels. Losing any one kills it.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem four_or_none (o : Vanishes u 2) (sz : T.card = 2) (ht : y ⊆ T)
    (support : ∀ x, u x ≠ 0 → x ∩ Y ⊆ T) (off : ∀ x, x ∩ Y = y → u x = 0) :
    face u Y T = 0 := by
  by_contra no
  have t := (o.project Y).minimum (weight_pos.mpr ⟨T,no⟩)
  have w : univ.filter (fun v => face u Y v ≠ 0) ⊂ T.powerset := by
    refine ⟨fun v hv => ?_,fun h => ?_⟩
    · apply mem_powerset.mpr
      by_contra a
      exact (mem_filter.mp hv).2 (sum_eq_zero fun x hx => by
        by_contra ne
        exact a ((mem_filter.mp hx).2 ▸ support x ne))
    exact (mem_filter.mp (h (mem_powerset.mpr ht))).2
      (sum_eq_zero fun x hx => off _ (mem_filter.mp hx).2)
  have j := card_lt_card w
  rw [card_powerset,sz] at j
  exact j.not_ge t

variable {D : Finset (Finset ι)}

theorem Saturated.pair_zero (a : Saturated (residualSpace f Y) Y D) (p : Pivot f Y)
    (hu : u ∈ residualSpace f Y) (ht : T ⊆ Y) (sz : T.card = 2)
    (sub : y ⊆ T) (z : ∀ x, x ∩ Y = y → u x = 0) (i : ι) :
    face (u*bit F i) Y T = 0 := by
  obtain ⟨_,⟨g,c,rfl⟩,s,e⟩ := a.local_reading
    (show f*deviation f Y i ∈ residualSpace f Y from ⟨_,p.centered_bit i,rfl⟩) ht sz
  have o : Vanishes (u*g) 2 := by
    have d := (full f Y).order p hu
    rw [a.four] at d
    exact d.mul_linear c.linear
  obtain ⟨h,d,rfl⟩ := full f _ _ hu
  have v := four_or_none o sz sub (Y := Y) (by
    intro x hx
    apply s
    exact mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hx)) (right_ne_zero_of_mul hx))
    (fun x hx => by simp [z x hx])
  have t : face (f*h*g) Y T = face (f*h*bit F i) Y T - face (f*h) Y T * predict f Y i T := by
    simp only [face,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro x hx
    have r := (mem_filter.mp hx).2
    have l := e x r
    simp only [Pi.mul_apply,deviation,predict_eq r] at l ⊢
    linear_combination h x * l
  have q : face (f*h) Y T = 0 := d.zero _ ht
  rwa [t,q,zero_mul,sub_zero] at v

theorem order_two_of_bits (hz : face u Y T = 0) (bits : ∀ i, face (u*bit F i) Y T = 0) :
    Vanishes (sliceAt Y T u) 2 := by
  intro S hs
  by_cases a : S = ∅
  · subst S
    rw [← hz]
    simp only [face,sum_filter,inter_empty,ite_true]
    apply sum_congr rfl
    intro x _
    by_cases q : x ∩ Y = T <;> simp [sliceAt,keep,q]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr a)
    omega)
  rw [← show face u Y T - face (u*bit F i) Y T = 0 by rw [hz,bits,sub_self]]
  simp only [face,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases w : i ∈ x <;> by_cases q : x ∩ Y = T <;>
    simp [sliceAt,keep,bit,q,w]

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
