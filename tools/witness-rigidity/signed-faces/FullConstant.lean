import FullWidths

/-!
# Large full layer at zero shift

Every column with a lower incidence leaves exactly four doubles
avoiding that column. Counting over all columns forces at least six
doubles. Twelve available incidences then force the seventh lower word
to be the constant.
-/

namespace SignedFaces.Six

open Finset Incidence

variable {S : Row} {a : Z → ℚ} {i : I} {z : Z}

theorem mem_two (m : z ∈ layer S 2) : z ∈ low S := by
  obtain ⟨p,q⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨p,fun f => by have := (wt_full _).mpr f; omega⟩

theorem layer_sum (S : Row) : ∑ i, (keep (layer S 2) i 1).card = (layer S 2).card * 2 := by
  rw [incidence]
  exact sum_const_nat (fun _ m => (mem_filter.mp m).2)

variable (h : Many S a 0)
include h

theorem Many.outside (p : 0 < (keep (low S) i 1).card) :
    (hit (layer S 2) i 1).card = 4 := by
  obtain ⟨u,n,e⟩ := h.sign p
  have eq : hit (layer S 2) i 1 = level (keep S i u) i 2 := by
    ext z
    rw [hit,layer,level,keep,mem_filter,mem_filter,mem_filter,mem_filter]
    constructor
    · rintro ⟨⟨m,l⟩,q⟩
      exact ⟨⟨m,by rw [q]; exact n.symm⟩,(weight_off q).trans l⟩
    rintro ⟨⟨m,d⟩,q⟩
    by_cases v : z i = 1
    · exact ⟨⟨m,(weight_off v).symm.trans q⟩,v⟩
    have := wt_off v
    have l : z ∈ low S := mem_filter.mpr ⟨m,fun f => by have := (wt_full z).mpr f; omega⟩
    have := h.width_zero l rfl
    omega
  rw [eq]
  exact (h.pattern e).four (by rw [mul_zero])

theorem Many.all_two : 6 ≤ (layer S 2).card := by
  obtain ⟨i,p⟩ : ∃ i, 0 < (keep (low S) i 1).card := by
    have q := min_mass (low S)
    rw [h.seven,← incidence] at q
    by_contra v
    have w : ∑ i, (keep (low S) i 1).card = 0 := sum_eq_zero fun i _ =>
      Nat.eq_zero_of_le_zero (le_of_not_gt fun t => v ⟨i,t⟩)
    omega
  have b := h.outside p
  have l := hit_add (layer S 2) i 1
  by_contra! e
  have q (j : I) : (keep (layer S 2) j 1).card ≤ 1 := by
    by_cases t : 0 < (keep (low S) j 1).card
    · have := h.outside t
      have := hit_add (layer S 2) j 1
      omega
    have g : keep (layer S 2) j 1 ⊆ keep (low S) j 1 := by
      intro z m
      obtain ⟨f,g⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨mem_two f,g⟩
    have := card_le_card g
    omega
  have total : ∑ j, (keep (layer S 2) j 1).card ≤ 6 :=
    (sum_le_sum (s := univ) (fun j _ => q j)).trans (by simp [I])
  rw [layer_sum] at total
  omega

theorem Many.constant : (fun _ => 1) ∈ S := by
  by_contra e
  have q : ∑ i, (keep (low S) i 1).card ≤ 12 :=
    (sum_le_sum (s := univ) (fun i _ => h.limit i)).trans (by simp [I])
  rw [incidence] at q
  have ub : ∑ z ∈ low S, (1 + if wt z = 2 then 1 else 0) ≤ 12 := by
    refine le_trans (sum_le_sum ?_) q
    intro z m
    have p : wt z ≠ 0 := fun r => e (wt_blank r ▸ (mem_filter.mp m).1)
    split_ifs <;> omega
  have p : (low S).filter (fun z => wt z = 2) = layer S 2 := by
    ext z
    rw [mem_filter]
    exact ⟨fun ⟨m,r⟩ => mem_filter.mpr ⟨(mem_filter.mp m).1,r⟩,
      fun m => ⟨mem_two m,(mem_filter.mp m).2⟩⟩
  rw [sum_add_distrib,sum_const_nat (m := 1) (fun _ _ => rfl),h.seven,
    sum_boole,Nat.cast_id,p] at ub
  have := h.all_two
  omega

#print axioms Many.constant

end SignedFaces.Six
