import SignedMajority

/-!
# A sign rule for three-site supports of size at most six

If a full coefficient had the wrong sign, removing it would leave all
coordinate differences strictly separating. Each short difference
would require both a singleton on that axis and a full neighbour of
the removed corner.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

theorem odd_away {n} (i : Fin (n+1)) (z : Words (n+1)) :
    dense (eraseSite i z) ↔ ∀ j, j ≠ i → z j ≠ 1 := by
  refine ⟨fun h j ne => ?_,fun h k => h _ (i.succAbove_ne k)⟩
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
  exact h k

theorem blank_away {n} (i : Fin (n+1)) (z : Words (n+1)) :
    unit (eraseSite i z) ↔ ∀ j, j ≠ i → z j = 1 := by
  refine ⟨fun h j ne => ?_,fun h k => h _ (i.succAbove_ne k)⟩
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
  exact h k

theorem third {n} (i j : Fin n) (l : 3 ≤ n) : ∃ k, k ≠ i ∧ k ≠ j := by
  obtain ⟨k,_,v⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i {j} : Finset (Fin n)).card < univ.card from
      (card_insert_le _ _).trans_lt (by simp; omega))
  exact ⟨k,by simpa using v⟩

abbrev K := Fin 3
abbrev Y := Words 3
abbrev Line := Finset Y
abbrev Pillar (i : K) (z : Y) := z i ≠ 1 ∧ ∀ j, j ≠ i → z j = 1
abbrev Near (z : Y) (i : K) (y : Y) := y i ≠ z i ∧ dense y ∧ ∀ j, j ≠ i → y j = z j
abbrev Short (T : Line) (i : K) := (keep T i 1).card ≤ 4

structure Tiny (T : Line) (b : Y → ℚ) (c : ℚ) : Prop where
  size : T.card ≤ 6
  legal : allowed c
  expr : IdentityAt T b c

variable {T : Line} {b : Y → ℚ} {c : ℚ} {z : Y} {i j : K} {u : Letter}

variable (h : Tiny T b c)
include h

theorem Tiny.min (i : K) (u : Letter) : 3 ≤ (keep T i u).card :=
  Six.two.kept h.legal ⟨b,h.expr⟩ i u

theorem Tiny.opt (e : (keep T i u).card = 3) : (drop T i u).card = 3 :=
  le_antisymm (card_image_le.trans e.le)
    (Six.two _ _ (shift h.legal u) (contraction (c := c) ⟨b,h.expr⟩ i u))

theorem Tiny.only (e : (keep T i u).card = 3) (hz : z ∈ T) (d : z i ≠ u) :
    dense (eraseSite i z) ∨ unit (eraseSite i z) :=
  pure_of_uniform Six.two_uniform (shift h.legal u) (contraction (c := c) ⟨b,h.expr⟩ i u)
    (h.opt e) _ (mem_image_of_mem _ (mem_filter.mpr ⟨hz,d⟩))

theorem Tiny.has_blank (e : (keep T i u).card = 3) :
    ∃ x ∈ T, ∀ k, k ≠ i → x k = 1 := by
  have p := contraction (S := T) (c := c) ⟨b,h.expr⟩ i u
  let R := drop T i u
  have eq : R.card = 3 := h.opt e
  have t := Six.lengths R 0
  have l := Six.single.kept (shift h.legal u) p 0 0
  have r := Six.single.kept (shift h.legal u) p 0 2
  have m := split_length R 0 1
  change 2 ≤ (keep R 0 0).card at l
  change 2 ≤ (keep R 0 2).card at r
  obtain ⟨w,mw⟩ := card_pos.mp (show 0 < (hits R 0 1).card by omega)
  obtain ⟨mem,q⟩ := mem_filter.mp mw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
  obtain ⟨v,d⟩ := mem_filter.mp hx
  exact ⟨x,v,(blank_away _ _).mp ((h.only e v d).resolve_left fun f => f 0 q)⟩

theorem Tiny.long (n : ¬Short T i) : ∃ u, u ≠ 1 ∧ (keep T i u).card = 3 := by
  have p := Six.lengths T i
  have l := h.min i 0
  have r := h.min i 2
  have := h.size
  unfold Short at n
  rcases show (keep T i 0).card = 3 ∨ (keep T i 2).card = 3 by omega with q|q
  · exact ⟨0,by decide,q⟩
  exact ⟨2,by decide,q⟩

theorem Tiny.propagate (hz : z ∈ T) (p : Pillar i z) (ne : j ≠ i) : Short T j := by
  by_contra v
  obtain ⟨u,n,e⟩ := h.long v
  rcases h.only e hz (by rw [p.2 j ne]; exact Ne.symm n) with f|f
  · obtain ⟨k,ki,kj⟩ := third i j (by decide)
    exact (odd_away _ _).mp f k kj (p.2 k ki)
  exact p.1 ((blank_away _ _).mp f i ne.symm)

theorem Tiny.all_long (n : ∀ i, ¬Short T i) : ∀ y ∈ T, dense y ∨ unit y := by
  obtain ⟨u,_,e⟩ := h.long (n 0)
  obtain ⟨z,hz,f⟩ := h.has_blank e
  have p : unit z := by
    intro k
    by_cases q : k = 0
    · rw [q]
      by_contra v
      exact n 1 (h.propagate hz (i := 0) ⟨v,f⟩ (by decide))
    exact f k q
  intro y m
  by_cases r : y = z
  · exact .inr (r.symm ▸ p)
  left
  intro k d
  have l : (hits T k 1).card ≤ 1 := by
    have := h.size
    have v := n k
    unfold Short at v
    have := split_length T k 1
    omega
  exact r (card_le_one.mp l y (mem_filter.mpr ⟨m,d⟩) z (mem_filter.mpr ⟨hz,p k⟩))

end SignedFaces.Cube
