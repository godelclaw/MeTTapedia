import Mettapedia.Combinatorics.WitnessRigidity.TriggerTail

/-!
# A proper filter one setting below the full filter
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {E : Type} [Fintype E] {r : ℕ} {a : Setting E r}
variable {F : Column E r} {P : Finset E → Prop} {e : E}

theorem proper : punctured E r ≠ univ := by
  intro h
  have hh : topWord E r ∈ punctured E r := by rw [h]; exact mem_univ _
  exact notMem_erase _ _ hh

theorem punctured_eq (hn : 2 ≤ Fintype.card (Site E r)) (ha : a ≠ topSetting E r) :
    missing (punctured E r) a = missing univ a := by
  have hd : center a ∈ punctured E r := mem_erase.mpr ⟨mt top_iff.mp ha,mem_univ _⟩
  ext e
  rw [mem_missing,mem_missing,and_iff_right hd,and_iff_right (mem_univ _)]
  apply not_congr
  constructor
  · rintro ⟨y,_,hy⟩
    exact ⟨y,mem_univ _,hy⟩
  rintro ⟨y,_,i,rfl,hi,_⟩
  have hs : bitsOf {i} ≠ topWord E r := by
    intro he
    have hu : (univ : Finset (Site E r)) ⊆ {i} :=
      fun j _ => bits_true.mp (congrFun he j)
    have hh := card_le_card hu
    rw [card_univ,card_singleton] at hh
    omega
  refine ⟨_,mem_erase.mpr ⟨hs,mem_univ _⟩,i,rfl,⟨hi.1,by simp [bits_true]⟩,?_⟩
  exact fun j hj => mem_singleton.mp (bits_true.mp hj.2)

theorem top_misses (E : Type) [Fintype E] (r : ℕ) :
    missing univ (topSetting E r) = univ := by
  ext e
  rw [mem_missing]
  simp [Single,Hit,topSetting]

theorem one_less {P : Finset E → Prop} (hn : 2 ≤ Fintype.card (Site E r))
    (h₀ : ¬ P ∅) (h₁ : P univ) :
    frequency (punctured E r) P + 1 = frequency (univ : Column E r) P := by
  let U := univ.filter fun a : Setting E r => P (missing univ a)
  have he : topSetting E r ∈ U := mem_filter.mpr ⟨mem_univ _,by rwa [top_misses]⟩
  have hh : (univ.filter fun a => P (missing (punctured E r) a)) =
      U.erase (topSetting E r) := by
    ext a
    by_cases ha : a = topSetting E r
    · have hd : center a ∉ punctured E r := by
        rw [top_iff.mpr ha]
        exact notMem_erase _ _
      simp only [mem_filter,off hd]
      simp [ha,h₀]
    simp [U,ha,punctured_eq hn ha]
  unfold frequency
  rw [hh]
  exact card_erase_add_one he

theorem runner_up {g : ℕ} (hn : 2 ≤ Fintype.card (Site E r))
    (hg : 0 < g) (ht : g < Fintype.card E) :
    IsGreatest {m : ℕ | ∃ F : Column E r, F ≠ univ ∧ frequency F (high g) = m}
      (frequency (univ : Column E r) (high g) - 1) := by
  have he := one_less (P := high g) hn (by simpa [high] using hg.ne')
    (by simpa [high] using ht.le)
  constructor
  · exact ⟨_,proper,by omega⟩
  rintro _ ⟨F,hF,rfl⟩
  have := upper_tail hg ht hF
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
