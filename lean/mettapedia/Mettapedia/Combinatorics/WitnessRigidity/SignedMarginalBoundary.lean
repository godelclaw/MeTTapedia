import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalTrace

/-!
# A minimal unobserved set forces exponential variation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

def boundary (t : Finset V) : Visible V := fun s => s ⊂ t

omit [Fintype V] [DecidableEq V] in
theorem lower_boundary (t : Finset V) : Lower (boundary t) :=
  fun _ _ h hu => ⟨Subset.trans h hu.1,fun hs => hu.2 (Subset.trans hs h)⟩

theorem boundary_coefficient (h : s ⊂ t) :
    coefficient (boundary t) s = -((-1 : ℤ) ^ (t.card - s.card)) := by
  let a := t \ s
  have ha : a.Nonempty := sdiff_nonempty.mpr h.2
  have he : (univ \ s).powerset.filter (fun u => boundary t (s ∪ u)) = a.powerset.erase a := by
    ext u
    rw [mem_filter,mem_powerset,mem_erase,mem_powerset]
    constructor
    · rintro ⟨hu,hl,hr⟩
      refine ⟨?_,fun i hi => mem_sdiff.mpr ⟨hl (mem_union_right _ hi),(mem_sdiff.mp (hu hi)).2⟩⟩
      intro hh
      apply hr
      rw [hh]
      exact (union_sdiff_of_subset h.1).ge
    · rintro ⟨hne,hu⟩
      refine ⟨Subset.trans hu (sdiff_subset_sdiff (subset_univ t) Subset.rfl),
        union_subset h.1 (Subset.trans hu sdiff_subset),fun he => hne (Subset.antisymm hu ?_)⟩
      intro i hi
      obtain ⟨hit,his⟩ := mem_sdiff.mp hi
      exact (mem_union.mp (he hit)).resolve_left his
  rw [mobius,← sum_filter,he,← card_sdiff_of_subset h.1]
  have hs := sum_erase_add a.powerset (fun u => (-1 : ℤ) ^ u.card)
    (mem_powerset.mpr (Subset.rfl : a ⊆ a))
  rw [sum_powerset_neg_one_pow_card_of_nonempty ha] at hs
  exact eq_neg_of_add_eq_zero_left hs

theorem boundary_price (t : Finset V) : price (boundary t) = 2 ^ t.card - 1 := by
  have he (s : Finset V) : |coefficient (boundary t) s| =
      if s ∈ t.powerset.erase t then 1 else 0 := by
    simp only [mem_erase,mem_powerset]
    split
    · next hs =>
      have h := Finset.ssubset_iff_subset_ne.mpr ⟨hs.2,hs.1⟩
      simp [boundary_coefficient h,abs_pow]
    · next hs =>
      have hn : ¬ boundary t s := fun h =>
        hs (And.symm (Finset.ssubset_iff_subset_ne.mp h))
      rw [zero_off (lower_boundary t) hn,abs_zero]
  have hh : univ.filter (fun s => s ∈ t.powerset.erase t) = t.powerset.erase t := by
    ext
    simp
  unfold price
  simp_rw [he]
  rw [← sum_filter,hh,sum_const,card_erase_of_mem (mem_powerset.mpr Subset.rfl),
    card_powerset,nsmul_eq_mul,mul_one,Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
  simp

theorem price_lower {t : Finset V} (ht : ¬ F t) (h : ∀ s, s ⊂ t → F s) :
    2 ^ t.card - (1 : ℤ) ≤ price F := by
  have he : F ⊓ principal t = boundary t := by
    ext s
    exact ⟨fun hs => ⟨hs.2,fun hh => ht ((Subset.antisymm hs.2 hh) ▸ hs.1)⟩,
      fun hs => ⟨h s hs,hs.1⟩⟩
  rw [← boundary_price,← he]
  exact trace_price F t

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
