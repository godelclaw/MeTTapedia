import ZeroColumns

/-!
# The two supports of size two

Any two distinct doubleton supports are disjoint. Four sites are used
by two pairs, so only one site remains for any singleton.
-/

namespace SignedFaces.Five

open Finset Incidence

variable {S : R} {a : V → ℚ} {z y : V}

theorem low_two (hz : z ∈ doubles S) : z ∈ lower S := by
  obtain ⟨m,l⟩ := mem_filter.mp hz
  exact low_mem m (by omega)

theorem low_one (hz : z ∈ singles S) : z ∈ lower S := by
  obtain ⟨m,l⟩ := mem_filter.mp hz
  exact low_mem m (by omega)

theorem two_card (hz : z ∈ doubles S) : (supp z).card = 2 := (mem_filter.mp hz).2
theorem one_card (hz : z ∈ singles S) : (supp z).card = 1 := (mem_filter.mp hz).2

variable (h : Center S a)
include h

theorem Center.closed (hz : z ∈ doubles S) (hy : y ∈ lower S) :
    supp y = supp z ∨ Disjoint (supp y) (supp z) := by
  obtain ⟨x,hx,n,p⟩ := h.mate hz
  by_cases q : supp y = supp z
  · exact .inl q
  right
  apply disjoint_left.mpr
  intro i iy iz
  have sub : ({x,z} : R) ⊆ keep (lower S) i 1 :=
    insert_subset (mem_filter.mpr ⟨low_two hx,(mem_supp x i).mp (by rwa [p])⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨low_two hz,(mem_supp z i).mp iz⟩))
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair n]; exact h.low_cap h.regular i)
  have m : y ∈ keep (lower S) i 1 := mem_filter.mpr ⟨hy,(mem_supp y i).mp iy⟩
  rw [← eq,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact q p
  exact q rfl

theorem Center.away (i : D) : ∃ z ∈ doubles S, z i = 1 := by
  obtain ⟨u,e,d⟩ := h.cover i 1
  obtain ⟨b,hb,_⟩ := h.small e d.symm
  have l := hb.two
  rw [h.twos d.symm] at l
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (l.trans card_image_le))
  exact ⟨z,mem_filter.mp hz⟩

theorem Center.blocks : ∃ z ∈ doubles S, ∃ y ∈ doubles S, Disjoint (supp z) (supp y) := by
  obtain ⟨z,hz,_⟩ := h.away 0
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < (supp z).card by rw [two_card hz]; decide)
  obtain ⟨y,hy,n⟩ := h.away j
  refine ⟨z,hz,y,hy,?_⟩
  exact (h.closed hy (low_two hz)).resolve_left fun e =>
    (mem_supp y j).mp (e ▸ mj) n

theorem Center.pair_count (hz : z ∈ doubles S) :
    ((doubles S).filter fun w => supp w = supp z).card = 2 := by
  obtain ⟨x,hx,ne,p⟩ := h.mate hz
  have eq : ((doubles S).filter fun w => supp w = supp z) = {x,z} := by
    ext w
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · exact fun ⟨m,f⟩ => h.unique (low_two hz) (low_two hx) ne p
        (by rw [(mem_filter.mp hz).2]; decide) _ (mem_filter.mp m).1 f
    rintro (rfl|rfl)
    · exact ⟨hx,p⟩
    exact ⟨hz,rfl⟩
  rw [eq,card_pair ne]

omit h in
theorem uncovered (hz : z ∈ doubles S) (hy : y ∈ doubles S) (d : Disjoint (supp z) (supp y)) :
    ((supp z ∪ supp y)ᶜ : Finset D).card = 1 := by
  rw [card_compl,card_union_of_disjoint d,two_card hz,two_card hy]
  simp [D]

omit h in
theorem in_compl {x : V} (u : Disjoint (supp x) (supp z)) (v : Disjoint (supp x) (supp y)) :
    supp x ⊆ (supp z ∪ supp y)ᶜ := by
  intro i m
  rw [mem_compl,mem_union]
  exact fun q => q.elim (disjoint_left.mp u m) (disjoint_left.mp v m)

theorem Center.four : (doubles S).card = 4 := by
  obtain ⟨z,hz,y,hy,d⟩ := h.blocks
  have alt (x : V) (mx : x ∈ doubles S) : supp x ≠ supp z ↔ supp x = supp y := by
    constructor
    · intro n
      have u := (h.closed hz (low_two mx)).resolve_left n
      rcases h.closed hy (low_two mx) with p|v
      · exact p
      have l := (card_le_card (in_compl u v)).trans (uncovered hz hy d).le
      rw [two_card mx] at l
      omega
    intro eq e
    have r := d
    rw [← eq,← e] at r
    have := disjoint_self.mp r
    have f := two_card mx
    rw [this] at f
    contradiction
  have l := card_filter_add_card_filter_not (s := doubles S) (fun x => supp x = supp z)
  have eq : ((doubles S).filter fun x => ¬supp x = supp z) =
      (doubles S).filter fun x => supp x = supp y := filter_congr alt
  rw [eq,h.pair_count hz,h.pair_count hy] at l
  exact l.symm

theorem Center.free (hz : z ∈ singles S) (hy : y ∈ doubles S) : Disjoint (supp z) (supp y) := by
  refine (h.closed hy (low_one hz)).resolve_left fun e => ?_
  have q := congrArg Finset.card e
  rw [one_card hz,two_card hy] at q
  contradiction

theorem Center.same (hz : z ∈ singles S) (hy : y ∈ singles S) : supp y = supp z := by
  obtain ⟨x,hx,t,ht,d⟩ := h.blocks
  have full (w : V) (hw : w ∈ singles S) : supp w = (supp x ∪ supp t)ᶜ :=
    eq_of_subset_of_card_le (in_compl (h.free hw hx) (h.free hw ht))
      (by rw [one_card hw,uncovered hx ht d])
  rw [full z hz,full y hy]

theorem Center.two (none : noConst S) : (singles S).card = 2 := by
  have l : (top S).card + (lower S).card = S.card := card_filter_add_card_filter_not dense
  have p := card_filter_add_card_filter_not (s := lower S) fun x => wt x = 1
  have q : ((lower S).filter fun x => wt x = 1) = singles S := by
    ext x
    exact ⟨fun m => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩,
      fun m => mem_filter.mpr ⟨low_one m,(mem_filter.mp m).2⟩⟩
  have r : ((lower S).filter fun x => ¬wt x = 1) = doubles S := by
    ext x
    constructor
    · intro m
      obtain ⟨n,d⟩ := mem_filter.mp m
      obtain ⟨v,f⟩ := mem_filter.mp n
      have := (h.shape v).resolve_left f
      have := none x v
      exact mem_filter.mpr ⟨v,by omega⟩
    intro m
    exact mem_filter.mpr ⟨low_two m,by rw [(mem_filter.mp m).2]; decide⟩
  rw [q,r,h.four] at p
  rw [h.eight h.regular,h.size] at l
  omega

/-- Contract inside one of the pairs of doubles. Both singletons
survive, and no constant can appear in the projection. -/
theorem Center.difference (none : noConst S) (hz : z ∈ singles S)
    (hy : y ∈ singles S) (ne : y ≠ z) : a z - a y = 1 ∨ a z - a y = -1 := by
  obtain ⟨x,hx,_⟩ := h.away 0
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (supp x).card by rw [two_card hx]; decide)
  have nq (w : V) (hw : w ∈ singles S) : w i = 1 := by
    by_contra v
    exact disjoint_left.mp (h.free hw hx) ((mem_supp w i).mpr v) m
  obtain ⟨u,e,d⟩ := h.cover i 1
  obtain ⟨b,hb,r⟩ := h.small e d.symm
  have n : ∀ t ∈ trim S i u, wt t ≠ 0 := by
    intro t ht f
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    have l := (mem_filter.mp hw).1
    have p := none _ l
    have s := del_size i w
    by_cases q : w i = 1
    · simp [q,f] at s
      omega
    simp [q,f] at s
    exact q (nq w (mem_filter.mpr ⟨l,s⟩))
  have stay (w : V) (hw : w ∈ singles S) : w ∈ keep S i u :=
    mem_filter.mpr ⟨(mem_filter.mp hw).1,by rw [nq w hw]; exact d⟩
  have lift (w : V) (hw : w ∈ singles S) : del i w ∈ singles (trim S i u) := by
    have t := del_size i w
    simp [nq w hw,(mem_filter.mp hw).2] at t
    exact mem_filter.mpr ⟨mem_image_of_mem _ (stay w hw),t.symm⟩
  have g := hb.difference n _ (lift z hz) _ (lift y hy)
    (fun p => ne (h.inj e (stay y hy) (stay z hz) p))
    ((supp_eq (nq y hy) (nq z hz)).mpr (h.same hz hy))
  rw [r z (stay z hz),r y (stay y hy),origin i z (nq z hz),origin i y (nq y hy)] at g
  rcases Six.signs u d.symm with v|v <;> rw [v] at g
  · rcases g with t|t
    · exact .inr (by linarith)
    exact .inl (by linarith)
  simpa using g

/-- With no constant, use the other pair as the site of contraction.
This avoids four-site patterns in which the weights of a pair differ. -/
theorem Center.equal (none : noConst S) (hz : z ∈ doubles S) :
    ∃ y ∈ doubles S, y ≠ z ∧ supp y = supp z ∧ a y = a z := by
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < (supp z).card by rw [two_card hz]; decide)
  obtain ⟨x,hx,n⟩ := h.away j
  have d := (h.closed hx (low_two hz)).resolve_left fun e =>
    (mem_supp x j).mp (e ▸ mj) n
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (supp x).card by rw [two_card hx]; decide)
  have f : z i = 1 := by
    by_contra v
    exact disjoint_left.mp d ((mem_supp z i).mpr v) m
  obtain ⟨y,hy,ne,p,b⟩ := h.mateAt hz f
  refine ⟨y,hy,ne,p,b none (fun w hw => ?_)⟩
  by_contra v
  exact disjoint_left.mp (h.free hw hx) ((mem_supp w i).mpr v) m

end SignedFaces.Five
