import FullCap

/-!
# Widths under the two-incidence budget

Erase one lower word. The six remaining words require at least five
incidences. A width-five word must share one of its axes with another
lower word. A width-three or width-four word must leave an active
axis outside its support. Both ways give an optimal projection in
which the forbidden width would be visible.
-/

namespace SignedFaces.Six

open Finset Incidence

variable {S : Row} {a : Z → ℚ} {c : ℚ} {i : I} {z : Z} {u : Letter}

theorem wt_blank {x : Z} (w : wt x = 0) : x = fun _ => 1 := by
  funext k
  by_contra v
  exact (card_pos.mpr (show (support x).Nonempty from ⟨k,(mem_support _ _).mpr v⟩)).ne' w

theorem min_mass (T : Row) : T.card ≤ (∑ z ∈ T, wt z) + 1 := by
  have q : (T.filter fun z => wt z = 0).card ≤ 1 :=
    card_le_one.mpr fun x mx y my =>
      (wt_blank (mem_filter.mp mx).2).trans (wt_blank (mem_filter.mp my).2).symm
  have p : ∑ z ∈ T, 1 ≤ ∑ z ∈ T, (wt z + if wt z = 0 then 1 else 0) :=
    sum_le_sum fun z _ => by split_ifs <;> omega
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one,sum_add_distrib,sum_boole,Nat.cast_id] at p
  exact p.trans (Nat.add_le_add_left q _)

theorem weight_off (d : z i = 1) : (off i z).card = wt z := by
  rw [off,erase_eq_of_notMem (by simp [support,d])]
  rfl

theorem wide_size (f : Wide i z) : (off i z).card = 5 := by
  have q : off i z = univ.erase i := by
    ext j
    rw [off,mem_erase,mem_erase,mem_support]
    exact ⟨fun ⟨v,_⟩ => ⟨v,mem_univ _⟩,fun ⟨v,_⟩ => ⟨v,f _ v⟩⟩
  rw [q,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

variable (h : Many S a c)
include h

theorem Many.room (m : z ∈ low S) : wt z + 5 ≤ ∑ i, (keep (low S) i 1).card := by
  have q := min_mass ((low S).erase z)
  rw [card_erase_of_mem m,h.seven] at q
  rw [incidence,← add_sum_erase (low S) wt m]
  omega

theorem Many.outer (m : z ∈ low S) (l : wt z ≤ 4) :
    ∃ i, z i = 1 ∧ 0 < (keep (low S) i 1).card := by
  by_contra v
  have p (i : I) : (keep (low S) i 1).card ≤ if z i ≠ 1 then 2 else 0 := by
    split_ifs with b
    · exact h.limit i
    exact le_of_not_gt fun q => v ⟨i,not_not.mp b,q⟩
  have g := (h.room m).trans (sum_le_sum (s := univ) (fun i _ => p i))
  rw [← sum_filter,sum_const_nat (m := 2) (fun _ _ => rfl)] at g
  change wt z + 5 ≤ wt z * 2 at g
  omega

theorem Many.shared (m : z ∈ low S) (l : wt z = 5) :
    ∃ i, z i ≠ 1 ∧ 2 ≤ (keep (low S) i 1).card := by
  by_contra v
  have p (i : I) : (keep (low S) i 1).card + (if z i ≠ 1 then 1 else 0) ≤ 2 := by
    split_ifs with b
    · have r : ¬2 ≤ (keep (low S) i 1).card := fun q => v ⟨i,b,q⟩
      omega
    exact h.limit i
  have g := sum_le_sum (s := univ) (fun i _ => p i)
  rw [sum_add_distrib,sum_boole,Nat.cast_id,sum_const_nat (m := 2) (fun _ _ => rfl),
    card_univ,Fintype.card_fin] at g
  have t : wt z + 5 + wt z ≤ 6 * 2 := (Nat.add_le_add_right (h.room m) (wt z)).trans g
  omega

theorem Many.no_four (e : Omit S i u) (m : z ∈ keep S i u) : (off i z).card ≠ 4 := by
  intro q
  have v := contraction (S := S) (c := c) ⟨a,h.expr⟩ i u
  have l : (drop S i u).card = 14 := le_antisymm (card_image_le.trans e.le)
    (five _ _ (shift h.legal u) v)
  have p := (SignedFaces.Five.columns Cube.regular _ _ (shift h.legal u) v l).2.1
  let y := cut i z
  have r : wt y = 4 := (size_cut _ _).trans q
  obtain ⟨j,d⟩ := SignedFaces.Five.inactive (x := y) (by omega)
  have f : nz y = univ.erase j := by
    apply eq_of_subset_of_card_le
    · intro k mk
      exact mem_erase.mpr ⟨fun g => (mem_filter.mp mk).2 (g.symm ▸ d),mem_univ _⟩
    rw [card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
    exact r.ge
  exact p y (mem_image_of_mem _ m) j (fun k n => (mem_filter.mp
    (show k ∈ nz y by rw [f]; simp [n])).2) d

theorem Many.width (m : z ∈ low S) : wt z ≤ 3 := by
  by_contra! p
  have t : wt z ≤ 6 := (card_filter_le _ _).trans (by simp)
  have v : wt z ≠ 6 := fun q => (mem_filter.mp m).2 ((wt_full z).mp q)
  rcases show wt z = 4 ∨ wt z = 5 by omega with q|q
  · obtain ⟨i,d,k⟩ := h.outer m q.le
    obtain ⟨u,n,e⟩ := h.sign k
    exact h.no_four e (mem_filter.mpr ⟨(mem_filter.mp m).1,by rw [d]; exact n.symm⟩)
      ((weight_off d).trans q)
  obtain ⟨i,d,k⟩ := h.shared m q
  have l := count_column S i
  have := h.size
  have := h.full
  have := h.bound i 0
  have := h.bound i 2
  have := lengths S i
  have off4 : (off i z).card = 4 := by have := wt_off d; omega
  by_cases b : z i = 0
  · exact h.no_four (show Omit S i 2 by unfold Omit; omega)
      (mem_filter.mpr ⟨(mem_filter.mp m).1,by rw [b]; decide⟩) off4
  exact h.no_four (show Omit S i 0 by unfold Omit; omega)
    (mem_filter.mpr ⟨(mem_filter.mp m).1,b⟩) off4

theorem Many.width_zero (m : z ∈ low S) (t : c = 0) : wt z ≤ 2 := by
  have w := h.width m
  obtain ⟨i,d,k⟩ := h.outer m (by omega)
  obtain ⟨u,n,e⟩ := h.sign k
  rcases (h.pattern e).shape (by rw [t,mul_zero]) z
      (mem_filter.mpr ⟨(mem_filter.mp m).1,by rw [d]; exact n.symm⟩) with p|p
  · have := wide_size p
    rw [weight_off d] at this
    omega
  rwa [weight_off d] at p

end SignedFaces.Six
