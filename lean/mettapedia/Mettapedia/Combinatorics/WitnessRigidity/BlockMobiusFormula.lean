import Mettapedia.Combinatorics.WitnessRigidity.BlockMobiusRealize

/-!
# Eliminating ordered histories under arbitrary residual observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
open Finset
open scoped Classical

variable {I J R : Type*} [DecidableEq I] [DecidableEq J] [CommRing R]

noncomputable section

open OrderedBlocks

variable {s : Finset J} {A : Finset I → Prop} {E : Finset J → Finset I}
  {a : Finset J → R} {w : Finset I → R}

theorem zeta (h : Realizes s A E) (m : Multiplicative s a)
    (p : ∀ t ⊆ s, t.Nonempty → w (E t) = -a t) (g : Finset I → R)
    {u : Finset J} (hu : u ⊆ s) :
    g (E u) = ∑ t ∈ u.powerset, a (u \ t) * evaluate A (E t) w g := by
  let F (t) := evaluate A (E t) w g
  have v := unfold_eval A (E u) w g
  rw [h.sum hu (fun b t => w b * evaluate A t w g)] at v
  have b : (∑ t ∈ u.powerset.erase u, w (E (u \ t)) * F t) =
      -(∑ t ∈ u.powerset.erase u, a (u \ t) * F t) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro t ht
    obtain ⟨d,r⟩ := mem_erase.mp ht
    have e : (u \ t).Nonempty := nonempty_iff_ne_empty.mpr fun k =>
      d (Subset.antisymm (mem_powerset.mp r) (sdiff_eq_empty_iff_subset.mp k))
    rw [p _ (sdiff_subset.trans hu) e,neg_mul]
  change F u = (∑ t ∈ u.powerset.erase u, w (E (u \ t)) * F t) + g (E u) at v
  rw [b] at v
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : u ⊆ u)),show u \ u = ∅ by simp,m.1,one_mul]
  exact (eq_neg_add_iff_add_eq.mp v).symm

theorem transform (h : Realizes s A E) (m : Multiplicative s a)
    (p : ∀ t ⊆ s, t.Nonempty → w (E t) = -a t) (g : Finset I → R) :
    evaluate A (E s) w g = ∑ u ∈ s.powerset, (-1:R)^(s \ u).card * a (s \ u) * g (E u) :=
  inverse m (fun t => evaluate A (E t) w g) (fun u => g (E u)) (fun _ hu => zeta h m p g hu)

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockMobius
