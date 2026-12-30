import Mettapedia.Combinatorics.WitnessRigidity.TriggerSum

/-!
# A missing singleton and a prohibited site both force strict loss
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

omit [Fintype I] in
theorem hit_empty (F : Finset (Finset I)) : hits F ∅ = ∅ :=
  subset_empty.mp (filter_subset _ _)

omit [Fintype I] in
theorem insert_always (h : (back F i).Nonempty) : i ∈ hits F (insert i ∅) := by
  obtain ⟨T,ht⟩ := h
  exact insert_back ⟨T,ht,disjoint_empty_left _⟩

theorem Clean.blocked (hc : Clean S F H i) (hi : i ∉ S) (hh : Antitone H)
    (h₀ : H ∅) (hb : ¬ H {i}) (hu : (back F i).Nonempty) (hc_inside : front F i ⊆ S.powerset) :
    front F i ⊆ back F i := by
  intro T ht
  by_contra hn
  have hx := pure_in (mem_powerset.mp (hc_inside ht)) false
  have he := hc _ hx
  have hf : ¬ H (hits F {i}) :=
    fun h => hb (hh (singleton_subset_iff.mpr (insert_always hu)) h)
  rw [row F H (mem_cube.mp hx _ hi)] at he
  simp [allowance,Good,(pure_neg T).1,(pure_neg T).2,ht,hn,hit_empty,h₀,hf,mark] at he

theorem Clean.includes (hc : Clean S F H i) (hi : i ∉ S) (hh : Antitone H)
    (h₀ : H ∅) (h₁ : ∅ ∈ front F i) (h₂ : ∅ ∈ back F i)
    (hf : front F i = R.powerset) (hu : front F i ∪ back F i = T.powerset)
    (hr : Supports S H R) (ht : T ⊆ S) : T ⊆ R := by
  intro j hj
  by_contra hn
  have he := (hc.both hh hi h₁ h₂ (singleton_subset_iff.mpr (ht hj))).1
  rw [hu,hf,hit_power,hit_power,inter_eq_left.mpr (singleton_subset_iff.mpr hj)] at he
  have hz : ({j} : Finset I) ∩ R = ∅ := by ext k; by_cases h : k = j <;> simp [h,hn]
  exact hn (hr.2 j (ht hj) (he (by rwa [hz])))

theorem Clean.shared (hc : Clean S F H i) (hi : i ∉ S) (hh : Antitone H)
    (h₀ : H {i}) (h₁ : ∅ ∈ front F i) (h₂ : ∅ ∈ back F i)
    (hf : front F i = R.powerset) (hu : front F i ∩ back F i = T.powerset)
    (hr : R ⊆ S) (ht : Supports S (nextTest H i) T) : R ⊆ T := by
  intro j hj
  by_contra hn
  have he := (hc.both hh hi h₁ h₂ (singleton_subset_iff.mpr (hr hj))).2
  rw [hu,hit_power] at he
  have hz : ({j} : Finset I) ∩ T = ∅ := by ext k; by_cases h : k = j <;> simp [h,hn]
  have hw := he (by rwa [hz])
  apply hn
  apply ht.2 j (hr hj)
  apply hh _ hw
  apply insert_subset (insert_back (show apart (back F i) {j} from
    ⟨∅,h₂,disjoint_empty_right _⟩))
  apply Subset.trans _ (insert_front F {j} i)
  rw [hf,hit_power,inter_eq_left.mpr (singleton_subset_iff.mpr hj)]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
