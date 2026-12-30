import Mettapedia.Combinatorics.WitnessRigidity.TriggerSlices

/-!
# The canonical counting recurrence keeps the whole forbidden family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

omit [Fintype I] in
theorem contract_ban :
    Ban Γ (insert i E) ↔ Ban (contract Γ i) E := by
  constructor
  · intro h T ht
    rintro (he|he)
    · exact h T (ht.trans (subset_insert _ _)) he
    exact h _ (insert_subset_insert i ht) he
  intro h T ht hg
  have hh : T.erase i ⊆ E := by
    intro j hj
    exact (mem_insert.mp (ht (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  apply h _ hh
  by_cases hu : i ∈ T
  · right
    rwa [insert_erase hu]
  left
  rwa [erase_eq_of_notMem hu]

theorem recurrence (Γ : Finset I → Prop) (hi : i ∉ S) :
    (model (insert i S) Γ).card =
      (model S Γ).card + (model S Γ).card + (model S (contract Γ i)).card := by
  have hh (T : Finset I) (Δ : Finset I → Prop) :
      (model T Δ).card = tally T (fun x => Ban Δ (active x)) := by rfl
  rw [hh,hh,hh,count_lines hi,as_sum,as_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have hn := mem_cube.mp hx i hi
  simp only [line,active_put hn]
  simp [contract_ban,add_assoc,add_comm]

theorem cross_put (hx : x i = none) (a b : Option Bool) :
    cross (put i a x) (put i b y) =
      if a = some true ∧ b = some false then insert i (cross x y) else cross x y := by
  ext j
  by_cases hj : j = i
  · subst j
    split_ifs with h <;> simp [mem_cross,hx,h]
  split_ifs <;> simp [mem_cross,put_other hj,hj]

theorem Safe.cut (h : Safe Γ X) (hi : i ∉ S) (b : Bool) : Safe Γ (cut S X i b) := by
  intro x hx y hy he
  obtain ⟨hx,hu⟩ := mem_cut.mp hx
  obtain ⟨hy,hv⟩ := mem_cut.mp hy
  have hn := mem_cube.mp hx _ hi
  have hm := mem_cube.mp hy _ hi
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> cases b <;>
    simpa [cross_put hn,cross_put hm] using
      h _ hu _ hv (by simp [cross_put hm,he])

theorem Safe.both (h : Safe Γ X) (hi : i ∉ S) :
    Safe (contract Γ i) (both S X i) := by
  intro x hx y hy he
  obtain ⟨hx,ha,_⟩ := mem_both.mp hx
  obtain ⟨hy,hb,hc⟩ := mem_both.mp hy
  have hn := mem_cube.mp hx _ hi
  have hm := mem_cube.mp hy _ hi
  rintro (hh|hh)
  · exact h _ ha _ hb (by simp [cross_put hm,he]) (by simpa [cross_put hn])
  exact h _ ha _ hc (by simp [cross_put hm,he]) (by simpa [cross_put hn])

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
