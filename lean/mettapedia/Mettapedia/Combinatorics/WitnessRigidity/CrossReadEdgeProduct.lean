import Mettapedia.Combinatorics.WitnessRigidity.CrossReadIsolated

/-!
# A product rule that permits frozen exterior readings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

variable {x : Bits I} {i j : I} {t : ℝ} {S T : Finset I}
variable [Fintype I] {m : Bits I → ℝ}
variable {J : Type*} {u v : J → I} {F : Finset J}

def FrozenOff (m : Bits I → ℝ) (x : Bits I) (S : Finset I) (F : Finset J)
    (u v : J → I) :=
  ∀ y, m y ≠ 0 → ∀ i ∈ S, (∀ j ∈ F, i ≠ u j ∧ i ≠ v j) → y i = x i

theorem frozen_cyl (hm : Distribution m) (h : FrozenOff m x S ∅ u v) :
    cyl m x S = 1 := by
  refine Eq.trans (sum_congr rfl fun y _ => ?_) hm.total
  by_cases hh : m y = 0
  · simp [hh]
  · have hg : Agrees x y S := fun i hi => h y hh i hi (by simp)
    simp [hg]

omit [Fintype I] in
theorem FrozenOff.remove {j : J} (h : FrozenOff m x S (insert j F) u v) :
    FrozenOff m x (S \ {u j,v j}) F u v := by
  intro y hy i hi he
  obtain ⟨hl,hr⟩ := mem_sdiff.mp hi
  simp only [mem_insert,mem_singleton,not_or] at hr
  apply h y hy i hl
  intro k hk
  rcases mem_insert.mp hk with rfl|ho
  · exact hr
  · exact he k ho

omit [Fintype I] in
theorem Pairs.same_mass (h : Pairs u v) {j k : J} (hk : k ≠ j) (S : Finset I)
    (x : Bits I) (t : ℝ) :
    localMass t x (u k) (v k) (S \ {u j,v j}) = localMass t x (u k) (v k) S := by
  simp [localMass,h.1.ne hk,h.2.1.ne hk,h.2.2,Ne.symm (h.2.2 j k)]

theorem Pairs.edgeProduct (h : Pairs u v) (hm : Distribution m)
    (he : ∀ j, Isolated m (u j) (v j) t)
    (hf : FrozenOff m x S F u v) :
    cyl m x S = ∏ j ∈ F, localMass t x (u j) (v j) S := by
  induction F using Finset.induction_on generalizing S with
  | empty => rw [frozen_cyl hm hf,prod_empty]
  | @insert j F hj ih =>
    rw [(he j).project,ih hf.remove,prod_insert hj]
    congr 1
    exact prod_congr rfl fun k hk => h.same_mass (show k ≠ j from fun hh => hj (hh ▸ hk)) S x t

theorem Pairs.likelihood (h : Pairs u v) (hm : Distribution m)
    (he : ∀ j, Isolated m (u j) (v j) t)
    (hf : FrozenOff m x (S ∪ T) F u v) (hx : m x ≠ 0) (ht : 0 ≤ t)
    (hd : Disjoint S T) :
    cyl m x (S ∪ T) =
      (∏ j ∈ F, factor t x (u j) (v j) S T) * (cyl m x S * cyl m x T) := by
  have hs : FrozenOff m x S F u v :=
    fun y hy i hi => hf y hy i (mem_union_left _ hi)
  have hr : FrozenOff m x T F u v :=
    fun y hy i hi => hf y hy i (mem_union_right _ hi)
  rw [h.edgeProduct hm he hf,h.edgeProduct hm he hs,h.edgeProduct hm he hr,
    ← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => factor_paid ht x _ _ ((he j).support hm hx) hd

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
