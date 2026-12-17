import FiveProfiles

/-!
# Rigidity of the deleted letter

If 22 words suffice then every column admits a deletion of length 14.
A deletion of length 14 must remove the neutral letter at every site.
-/

namespace SignedFaces.Six

open Finset Incidence

structure Small (S : Row) (a : Z → ℚ) (c : ℚ) : Prop where
  size : S.card ≤ 22
  floor : ∀ i u, 14 ≤ (keep S i u).card
  pattern : ∀ i u, (keep S i u).card = 14 →
    Pattern (keep S i u) i (coeff a i u) (-slope u * c)

variable {S : Row} {a : Z → ℚ} {c : ℚ}

abbrev Omit (S : Row) (i : I) (u : Letter) := (keep S i u).card = 14
def hit (S : Row) (i : I) (u : Letter) := S.filter fun z => z i = u
abbrev Missing (S : Row) (i : I) := ∃ z ∈ S, z i = 1 ∧ Wide i z

theorem hit_add (S : Row) (i : I) (u : Letter) :
    (hit S i u).card + (keep S i u).card = S.card :=
  card_filter_add_card_filter_not (s := S) fun z => z i = u

theorem Small.cap (h : Small S a c) (i : I) (u : Letter) : (hit S i u).card ≤ 8 := by
  have := hit_add S i u
  have := h.floor i u
  have := h.size
  omega

theorem Small.pick (h : Small S a c) (i : I) : ∃ u, Omit S i u := by
  have two := lengths S i
  have l := h.floor i 0
  have m := h.floor i 1
  have r := h.floor i 2
  have := h.size
  have p : Omit S i 0 ∨ Omit S i 1 ∨ Omit S i 2 := by unfold Omit; omega
  rcases p with e | e | e
  · exact ⟨0,e⟩
  · exact ⟨1,e⟩
  · exact ⟨2,e⟩

/-- A word missing only site i fixes every optimal letter elsewhere. -/
theorem Small.force (h : Small S a c) {i j : I} (ne : j ≠ i) {z : Z}
    (mem : z ∈ S) (zero : z i = 1) (wide : Wide i z)
    {u : Letter} (e : Omit S j u) : z j = u := by
  by_contra f
  exact (h.pattern j u e).gap z (mem_filter.mpr ⟨mem,f⟩) i ne wide zero

theorem Small.unique (h : Small S a c) (i : I) :
    (S.filter fun z => z i = 1 ∧ Wide i z).card ≤ 1 := by
  apply card_le_one.mpr
  intro z hz y hy
  obtain ⟨mz,ez,wz⟩ := mem_filter.mp hz
  obtain ⟨my,ey,wy⟩ := mem_filter.mp hy
  funext j
  by_cases ne : j = i
  · exact ne.symm ▸ ez.trans ey.symm
  obtain ⟨u,e⟩ := h.pick j
  exact (h.force ne mz ez wz e).trans (h.force ne my ey wy e).symm

theorem top_neutral (S : Row) (i : I) : top (keep S i 1) i = cube S := by
  ext z
  simp only [top, keep, cube, mem_filter]
  exact ⟨fun ⟨⟨m,ne⟩,w⟩ => ⟨m,fun j => if e : j = i then by rw [e]; exact ne else w j e⟩,
    fun ⟨m,w⟩ => ⟨⟨m,w i⟩,fun j _ => w j⟩⟩

theorem third (i j : I) : ∃ k, k ≠ i ∧ k ≠ j := by
  obtain ⟨k,_,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i {j} : Finset I).card < (univ : Finset I).card from
      (card_insert_le _ _).trans_lt (by simp [I]))
  exact ⟨k,by simpa using n⟩

abbrev opp (u : Letter) := Equiv.swap 0 2 u

theorem opp_spec (u : Letter) (e : u ≠ 1) : opp u ≠ 1 ∧ opp u ≠ u ∧
    ∀ v : Letter, v ≠ 1 → v ≠ u → v = opp u := by
  fin_cases u <;> first | contradiction | decide

/-- An optimal neutral deletion prevents an optimal signed deletion at
a different site. No word can supply the missing four full projections. -/
theorem Small.propagate (h : Small S a c) {i j : I} (ne : i ≠ j)
    (neutral : Omit S i 1) {u : Letter} (e : Omit S j u) : u = 1 := by
  by_contra bad
  have p := h.pattern i 1 neutral
  have four := p.half j ne.symm (opp u) (opp_spec u bad).1
  rw [top_neutral] at four
  have sub : top (keep S j u) j ⊆ (cube S).filter fun z => z j = opp u := by
    intro z hz
    obtain ⟨hz,w⟩ := mem_filter.mp hz
    obtain ⟨m,d⟩ := mem_filter.mp hz
    have nz : z j ≠ 1 := fun r => w i ne (h.force ne m r w neutral)
    have f : Full z := fun k => if v : k = j then by rw [v]; exact nz else w k v
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,f⟩,(opp_spec u bad).2.2 _ nz d⟩
  have l := card_le_card sub
  rw [(h.pattern j u e).eight, four] at l
  omega

variable {i : I} {u : Letter}

theorem Small.major (h : Small S a c) (i : I) (u : Letter)
    (e : 8 ≤ (hit S i u).card) : Omit S i u := by
  have := hit_add S i u
  have := h.size
  have := h.floor i u
  unfold Omit
  omega

theorem Small.count (h : Small S a c) (e : Omit S i u) (nu : u ≠ 1) :
    7 ≤ ((cube S).filter fun z => z i = opp u).card ∧
    (¬Missing S i → 8 ≤ ((cube S).filter fun z => z i = opp u).card) := by
  let A := (cube S).filter fun z => z i = opp u
  let B := S.filter fun z => z i = 1 ∧ Wide i z
  have sub : top (keep S i u) i ⊆ A ∪ B := by
    intro z hz
    obtain ⟨hz,w⟩ := mem_filter.mp hz
    obtain ⟨m,d⟩ := mem_filter.mp hz
    by_cases q : z i = 1
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨m,q,w⟩))
    have f : Full z := fun k => if v : k = i then by rw [v]; exact q else w k v
    exact mem_union.mpr (.inl
      (mem_filter.mpr ⟨mem_filter.mpr ⟨m,f⟩,(opp_spec u nu).2.2 _ q d⟩))
  have card := (card_le_card sub).trans (card_union_le A B)
  rw [(h.pattern i u e).eight] at card
  have small : B.card ≤ 1 := h.unique i
  change 7 ≤ A.card ∧ (¬Missing S i → 8 ≤ A.card)
  refine ⟨by omega, fun no => ?_⟩
  have none : B = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    exact no ⟨z,mem_filter.mp hz⟩
  rw [none, card_empty, Nat.add_zero] at card
  exact card

theorem sub_hit (S : Row) (i : I) (u : Letter) :
    ((cube S).filter fun z => z i = u) ⊆ hit S i u :=
  filter_subset_filter _ (filter_subset _ _)

/-- If both signs are optimal then there is no word missing a
different site. Otherwise the other sign occurs on at most seven
words, forcing a word missing exactly the current site. -/
theorem Small.again (h : Small S a c) {j : I} (ne : i ≠ j) (mj : Missing S j)
    (e : Omit S i u) (nu : u ≠ 1) : Missing S i := by
  by_contra n
  have l := ((h.count e nu).2 n).trans (card_le_card (sub_hit S i (opp u)))
  obtain ⟨z,m,d,w⟩ := mj
  exact (opp_spec u nu).2.1
    ((h.force ne m d w (h.major i (opp u) l)).symm.trans (h.force ne m d w e))

theorem Small.no_short (h : Small S a c) (no : ∀ i, ¬Omit S i 1)
    (e : Omit S i u) {z : Z} (hz : z ∈ S) (short : ¬Full z) (v : z i = opp u) : False := by
  have nu : u ≠ 1 := by rintro rfl; exact no i e
  have l := h.count e nu
  have strict : ((cube S).filter fun y => y i = opp u).card < (hit S i (opp u)).card := by
    apply card_lt_card
    exact ⟨sub_hit _ _ _, fun sub =>
      short (mem_filter.mp (mem_filter.mp (sub (mem_filter.mpr ⟨hz,v⟩))).1).2⟩
  have lower := l.1.trans_lt strict
  have both := h.major i (opp u) lower
  have missing : Missing S i := by
    by_contra n
    exact (h.cap i (opp u)).not_gt ((l.2 n).trans_lt strict)
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨r,s⟩ := h.pick j
  obtain ⟨y,m,d,w⟩ := h.again ne missing s (by rintro rfl; exact no j s)
  exact (opp_spec u nu).2.1
    ((h.force ne.symm m d w both).symm.trans (h.force ne.symm m d w e))

theorem Small.neutral (h : Small S a c) (j : I) : Omit S j 1 := by
  have one : ∃ i, Omit S i 1 := by
    by_contra neg
    have no : ∀ i, ¬Omit S i 1 := fun i e => neg ⟨i,e⟩
    obtain ⟨u,e⟩ := h.pick 0
    obtain ⟨i,_,clash⟩ := (h.pattern 0 u e).clash
    obtain ⟨v,f⟩ := h.pick i
    have nv : v ≠ 1 := by rintro rfl; exact no i f
    obtain ⟨z,hz,nz,r⟩ := clash (opp v) (opp_spec v nv).1
    exact h.no_short no f (mem_filter.mp hz).1 (fun full => nz fun k _ => full k) r
  obtain ⟨i,hi⟩ := one
  by_cases ne : i = j
  · exact ne ▸ hi
  obtain ⟨u,e⟩ := h.pick j
  exact h.propagate ne hi e ▸ e

end SignedFaces.Six
