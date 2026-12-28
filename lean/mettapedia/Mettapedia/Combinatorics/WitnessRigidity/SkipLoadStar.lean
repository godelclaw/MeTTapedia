import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadColor

/-!
# If the star test fails, few edges can meet unread vertices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable {D : B → Finset I} {a c : B}
variable [Fintype B]
variable {x : Bits I} {d : B → Block I} {side : I → Bool} {t : Bool}
variable {C : Type*} {pal : C → Finset (I × I)} {ℓ : ℕ}

def Absent (G : I → I → Prop) (side : I → Bool) (pal : C → Finset (I × I))
    (d : B → Block I) (ℓ : ℕ) (x : Bits I) :=
  ∀ u, ¬ Event G side pal d ℓ u x

variable [Nonempty I]

theorem Absent.star (h : Absent G side pal d ℓ x) (hs : Across G side)
    (hx : Pass d x) (hn : a ≠ c) (t : Bool) :
    (usable G side d x a c t).card ≤ loss (hits d a c side t x) (zeros d a c x) + ℓ := by
  let S := shared d a c x
  let r := asIndex (S.filter fun i => x i = true ∧ side i = t)
  let e := asIndex (S.filter fun i => x i = false)
  let m := asIndex (usable G side d x a c t)
  by_contra! hh
  exact h (a,c,.inr (t,m,r,e)) ⟨hn,hh.le,hx,realize hs _ _ _ _ _,rfl,rfl⟩

theorem Absent.prune (h : Absent G side pal d ℓ x) (hs : Across G side)
    (hx : Pass d x) (a c : B) :
    (pruned G (pool G d x) (spare G d x) a c).card ≤
      1200000 * (twiceIn d x a c).card + 2 * ℓ := by
  by_cases hn : a = c
  · have hh : pruned G (pool G d x) (spare G d x) a c = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ hp => (arm_facts hp).2.2.1 hn
    simp [hh]
  have hh := sum_le_sum (s := univ) (fun t _ => h.star hs hx hn t)
  rw [both_colors,sum_add_distrib,total_loss,sum_const,card_univ,Fintype.card_bool,smul_eq_mul] at hh
  rw [twiceIn,ite_eq_right hn]
  exact hh

theorem Absent.prune_all (h : Absent G side pal d ℓ x) (hs : Across G side)
    (hx : Pass d x) :
    (∑ a, ∑ c, (pruned G (pool G d x) (spare G d x) a c).card) ≤
      2400000 * (repeated d x).card + 2 * Fintype.card B ^ 2 * ℓ := by
  have hh := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ) (fun c _ => h.prune hs hx a c))
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at hh
  refine hh.trans (Nat.add_le_add ?_ ?_)
  · have hu := all_shared d x
    omega
  · exact le_of_eq (by ring)

theorem Absent.skipped (h : Absent G side pal d ℓ x) (hs : Across G side)
    (hg : Sparse G k) (hh : Half G) (hc : Correct G d) (hx : Pass d x)
    (ha : ∀ a, ((d a).reads x).card ≤ k)
    (hr : 10000 * (repeated d x).card ≤ Fintype.card I)
    (hl : 2 * Fintype.card B ^ 2 * ℓ ≤ Fintype.card I) :
    2 * (∑ a, countTo G (pool G d x a) (spare G d x)) ≤ 25 * Fintype.card I := by
  have hd := pool_apart G d x
  have h₁ := h.prune_all hs hx
  have h₂ := prune_count hg hd (fun a => pool_cap (ha a)) (spare_half hh hc hx)
  have h₃ := reach_count hg hd (fun a => pool_cap (ha a))
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
