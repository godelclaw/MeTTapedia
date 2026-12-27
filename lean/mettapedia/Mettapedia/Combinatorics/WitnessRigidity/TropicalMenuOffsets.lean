import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuRank
import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuDiscrete

/-!
# Tropical rank ignores offsets and includes triangular size at zero price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
open Finset Priced SpokeFit PatternRate CostDual
open scoped Classical

variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {q : I → ℝ} {ε : ℝ} {n m k : ℕ}
variable [Fintype W]

omit [Fintype W] in
theorem offsets_iff [Fintype I] (u : W → ℝ) (v : X → ℝ) :
    Minor R (fun a b => p a b + u a + v b) w x ↔ Minor R p w x := by
  have eq (σ : Equiv.Perm I) : ∑ i, u (w (σ i)) = ∑ i, u (w i) :=
    Equiv.sum_comp σ (u ∘ w)
  simp only [Minor,sum_add_distrib,eq,add_lt_add_iff_right]

theorem offsets (u : W → ℝ) (v : X → ℝ) :
    rank R (fun a b => p a b + u a + v b) = rank R p := by
  apply le_antisymm
  · obtain ⟨_,_,a⟩ := maximal R (fun a b => p a b + u a + v b)
    exact ((offsets_iff u v).mp a).bound
  obtain ⟨_,_,a⟩ := maximal R p
  exact ((offsets_iff u v).mpr a).bound

theorem rank_zero (R : W → X → Prop) : rank R (fun _ _ => 0) = ordered R := by
  apply le_antisymm
  · obtain ⟨_,_,a⟩ := maximal R (fun _ _ => 0)
    simpa only [Fintype.card_fin] using ordered_bound a.zero
  obtain ⟨w,x,h⟩ := ordered_pattern R
  have l : Local R (fun _ _ => 0) w x (fun i => (i.val : ℝ)) := by
    refine ⟨h.2.2.1,fun i j e n => ?_⟩
    have le : i < j := lt_of_not_ge (fun ge => n (h.2.2.2 _ _ ge e))
    simp only [zero_add,Nat.cast_lt]
    exact Fin.lt_def.mp le
  exact l.minor.bound

theorem separable (R : W → X → Prop) (u : W → ℝ) (v : X → ℝ) :
    rank R (fun a b => u a + v b) = ordered R := by
  simpa only [zero_add,rank_zero] using offsets (R := R) (p := fun _ _ => 0) u v

end Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
