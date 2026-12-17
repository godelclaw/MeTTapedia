import FullScore

/-!
# Five-site columns

Each site has room for at most two non-full rows bearing signs. A
width-four row would use one of those places in each of four columns.
Deleting it leaves no room for two columns with conflicting low signs.
-/

namespace SignedFaces.Five

open Finset Incidence

variable {S : R} {a : V → ℚ} {c : ℚ} {i j : D} {u : Letter} {z : V}

theorem top_lower (S : R) (i : D) (u : Letter) :
    (fibre (top S) i u).card + (fibre (lower S) i u).card = (fibre S i u).card := by
  have x : fibre (top S) i u = (fibre S i u).filter dense := by
    ext z
    simp [fibre,top,and_assoc,and_comm]
  have y : fibre (lower S) i u = (fibre S i u).filter fun z => ¬dense z := by
    ext z
    simp [fibre,lower,and_comm,and_left_comm]
  rw [x,y]
  exact card_filter_add_card_filter_not dense

theorem signs_add (S : R) (i : D) : (fibre S i 0).card + (fibre S i 2).card =
    (keep S i 1).card := by
  have q : fibre S i 0 = (keep S i 1).filter fun z => z i = 0 := by
    ext z
    simp only [fibre,keep,mem_filter]
    generalize z i = r
    fin_cases r <;> simp
  have p : fibre S i 2 = (keep S i 1).filter fun z => z i ≠ 0 := by
    ext z
    simp only [fibre,keep,mem_filter]
    generalize z i = r
    fin_cases r <;> simp
  rw [q,p]
  exact card_filter_add_card_filter_not (s := keep S i 1) fun z => z i = 0

theorem exists_two (i j : D) : ∃ k, k ≠ i ∧ k ≠ j := by
  obtain ⟨k,_,q⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i {j} : Finset D).card < (univ : Finset D).card from
      (card_insert_le _ _).trans_lt (by simp [D]))
  exact ⟨k,by simpa using q⟩

variable (h : MinSet S a c)
include h

theorem MinSet.low_cap (reg : Regular) (i : D) : (keep (lower S) i 1).card ≤ 2 := by
  have u := top_lower S i 0
  have v := top_lower S i 2
  have p := split_top S i 0 (by decide)
  rw [show opp 0 = 2 by decide,h.eight reg] at p
  have l := signs_add (lower S) i
  have := h.cap i 0
  have := h.cap i 2
  omega

theorem MinSet.clash (reg : Regular) (e : Tight S i u) (d : u ≠ 1) (j : D) (ne : j ≠ i) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ v : Letter, v ≠ 1 → ∃ z ∈ lower S, z i ≠ u ∧ z k = v := by
  obtain ⟨b,hb,_⟩ := h.head reg e
  have four := (h.top_size e).trans (h.signed_count reg e d)
  obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq ne
  obtain ⟨t,m,w⟩ := hb.clash four r
  refine ⟨_,i.succAbove_ne t,Fin.succAbove_right_injective.ne m,fun v nv => ?_⟩
  obtain ⟨y,hy,q⟩ := w _ nv
  obtain ⟨p,n⟩ := mem_filter.mp hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp p
  obtain ⟨l,g⟩ := mem_filter.mp hz
  exact ⟨z,mem_filter.mpr ⟨l,fun f => n fun j => f _⟩,g,q⟩

theorem MinSet.clear (reg : Regular) (hz : z ∈ S) (w : openAt i z) : z i ≠ 1 := by
  intro f
  obtain ⟨j,ne⟩ := exists_ne i
  have active := w j ne
  have t : Tight S j (z j) := by
    by_cases q : Tight S j 1
    · obtain ⟨b,hb,_⟩ := h.head reg q
      have l : (top (trim S j 1)).card = 8 := by
        rw [h.top_size q,cnt,top_one,h.eight reg]
      have m : del j z ∈ lower (trim S j 1) := by
        refine mem_filter.mpr ⟨mem_image_of_mem (del j) (mem_filter.mpr ⟨hz,active⟩),?_⟩
        exact fun e => (dense_del j z).mp e i ne.symm f
      have d := hb.rest l _ m
      obtain ⟨k,ki,kj⟩ := exists_two i j
      obtain ⟨p,rfl⟩ := Fin.exists_succAbove_eq kj
      have pos : 0 < (supp (del j z)).card := card_pos.mpr
        ⟨p,(mem_supp _ _).mpr (w _ ki)⟩
      exact False.elim (pos.ne' d)
    have s := h.signs j q
    generalize z j = v at active ⊢
    fin_cases v
    · exact s.1
    · exact False.elim (active rfl)
    exact s.2
  obtain ⟨k,_,ki,fork⟩ := h.clash reg t active i ne.symm
  obtain ⟨x,hx,xj,xk⟩ := fork 0 (by decide)
  obtain ⟨y,hy,yj,yk⟩ := fork 2 (by decide)
  have ex : x ≠ y := by rintro rfl; rw [xk] at yk; contradiction
  have dx : x ≠ z := fun e => xj (congrFun e j)
  have dy : y ≠ z := fun e => yj (congrFun e j)
  have sub : ({x,y,z} : R) ⊆ keep (lower S) k 1 :=
    insert_subset (mem_filter.mpr ⟨hx,by rw [xk]; decide⟩)
      (insert_subset (mem_filter.mpr ⟨hy,by rw [yk]; decide⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hz,fun v => v i f⟩,w k ki⟩)))
  have l := (card_le_card sub).trans (h.low_cap reg k)
  simp [ex,dx,dy] at l

theorem MinSet.half (reg : Regular) (i : D) (u : Letter) (d : u ≠ 1) :
    (fibre (top S) i u).card = 4 := by
  obtain ⟨v,e,n⟩ := h.cover i 1
  have q := h.signed_count reg e n.symm
  unfold cnt at q
  rw [signed_all n.symm (fun _ => h.clear reg)] at q
  by_cases f : u = v
  · rw [f]
    have r := split_top S i v n.symm
    rw [h.eight reg] at r
    omega
  rw [(Six.opp_spec v n.symm).2.2 _ d f]
  exact q

theorem MinSet.low_one (reg : Regular) (i : D) (u : Letter) (d : u ≠ 1) :
    (fibre (lower S) i u).card ≤ 1 := by
  have l := top_lower S i u
  rw [h.half reg i u d] at l
  have := h.cap i u
  omega

omit h in
theorem columns (reg : Regular) : Six.Columns := by
  intro c S hc hs e
  obtain ⟨a,ha⟩ := hs
  have m : MinSet S a c := ⟨e,hc,ha⟩
  refine ⟨m.eight reg,fun z hz i w => m.clear reg hz w,?_,m.half reg⟩
  obtain ⟨u,t,v⟩ := m.cover 0 1
  obtain ⟨k,_,_,cl⟩ := m.clash reg t v.symm 1 (by decide)
  refine ⟨k,fun r d => ?_⟩
  obtain ⟨z,mz,_,p⟩ := cl r d
  exact ⟨z,(mem_filter.mp mz).1,(mem_filter.mp mz).2,p⟩

end SignedFaces.Five
