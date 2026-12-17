import FullQuarters

/-!
# Four-site regularity, without enumeration

Three binary words of length four agree pairwise somewhere in two
columns. The four uniform full scores therefore need a correction on
at least one pair of sites. Both sites exhibit all three letters in
equal numbers.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

variable {S : Row} {a : Z → ℚ} {c : ℚ} {i j : I} {x y z : Z}

theorem agreement (fx : dense x) (fy : dense y) (fz : dense z) (i : I) :
    x i = y i ∨ x i = z i ∨ y i = z i := by
  by_cases n : x i = y i
  · exact .inl n
  by_cases r : x i = z i
  · exact .inr (.inl r)
  have f := (Six.opp_spec _ (fx i)).2.2
  exact .inr (.inr ((f _ (fy i) (Ne.symm n)).trans (f _ (fz i) (Ne.symm r)).symm))

theorem shared_pair (fx : dense x) (fy : dense y) (fz : dense z) :
    ∃ i j, i ≠ j ∧
      (ask i j x = ask i j y ∨ ask i j x = ask i j z ∨ ask i j y = ask i j z) := by
  let f (i : I) : Fin 3 := if x i = y i then 0 else if x i = z i then 1 else 2
  have p (i : I) : (f i = 0 → x i = y i) ∧ (f i = 1 → x i = z i) ∧ (f i = 2 → y i = z i) := by
    have := agreement fx fy fz i
    unfold f
    split_ifs <;> simp_all
  obtain ⟨i,_,j,_,n,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := univ) (t := univ) (f := f) (by decide) (fun _ _ => mem_univ _)
  refine ⟨i,j,n,?_⟩
  rcases show f i = 0 ∨ f i = 1 ∨ f i = 2 by
    generalize f i = u; fin_cases u <;> simp with v|v|v
  · exact .inl ((ask_cell i j fy fx).mpr (by simp [(p i).1 v,(p j).1 (e.symm.trans v)]))
  · exact .inr (.inl ((ask_cell i j fz fx).mpr
      (by simp [(p i).2.1 v,(p j).2.1 (e.symm.trans v)])))
  exact .inr (.inr ((ask_cell i j fz fy).mpr
    (by simp [(p i).2.2 v,(p j).2.2 (e.symm.trans v)])))

variable (h : Nine S a c)
include h

theorem Nine.need_pair (l : (top S).card = 4) :
    ∃ z ∈ lower S, ∃ i j, i ≠ j ∧ z i ≠ 1 ∧ z j ≠ 1 := by
  obtain ⟨x,y,z,t,xy,xz,_,yz,_,_,e⟩ := card_eq_four.mp l
  have mx : x ∈ top S := by simp [e]
  have my : y ∈ top S := by simp [e]
  have mz : z ∈ top S := by simp [e]
  obtain ⟨i,j,n,v⟩ := shared_pair (mem_filter.mp mx).2 (mem_filter.mp my).2 (mem_filter.mp mz).2
  have r : ¬Free S {i,j} := by
    intro f
    have inj := ask_size (h.ask_all n f) l.le
    rcases v with v|v|v
    · exact xy (inj mx my v)
    · exact xz (inj mx mz v)
    exact yz (inj my mz v)
  rw [free_iff] at r
  push Not at r
  obtain ⟨w,m,sub⟩ := r
  have two : (({i,j} : Sites)ᶜ).card = 2 := by
    rw [card_compl,card_insert_of_notMem (by simpa using n),card_singleton]; decide
  obtain ⟨k,b,d,q⟩ := card_eq_two.mp two
  rw [q] at sub
  exact ⟨w,m,k,b,d,(mem_supp _ _).mp (sub (by simp)),(mem_supp _ _).mp (sub (by simp))⟩

theorem Nine.clash (m : Mild S) (i : I) : ∃ j, j ≠ i ∧ EvenAt S j := by
  obtain ⟨z,hz,j,k,n,p,q⟩ := h.need_pair (h.mild m).1
  by_cases r : j = i
  · exact ⟨k,r ▸ n.symm,(h.cases m k).resolve_left fun e => p (h.tight_low e hz q _ n)⟩
  exact ⟨j,r,(h.cases m j).resolve_left fun e => q (h.tight_low e hz p _ n.symm)⟩

theorem Nine.header : Header S a := by
  by_cases m : Mild S
  · obtain ⟨l,r⟩ := h.mild m
    refine ⟨.inl l,fun z hz => by rw [l]; norm_num; exact r z hz,?_,fun v => by omega⟩
    intro _ i
    obtain ⟨j,n,e⟩ := h.clash m i
    refine ⟨j,n,fun u d => ?_⟩
    obtain ⟨w,p⟩ := card_pos.mp ((h.both m e u d).symm ▸ (by decide : 0 < 1))
    exact ⟨w,mem_filter.mp p⟩
  unfold Mild at m
  push Not at m
  obtain ⟨i,u,d,e⟩ := m
  obtain ⟨l,v,r⟩ := h.eight e d
  exact ⟨.inr l,fun z hz => by rw [l]; norm_num; exact r z hz,fun e => by omega,fun _ => v⟩

omit h in
theorem regular : Regular := fun _ _ _ a b e => Nine.header ⟨b,a,e⟩

#print axioms regular

end SignedFaces.Cube
