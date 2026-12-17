import ZeroEdges

/-!
# Alternatives for a low face across an edge

Two active faces whose projections cover every assignment must either
include a constant projection or project to opposite literals.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

abbrev Live (S : Row) (i : I) := keep (lower S) i 1

variable {S : Row} {a : Z → ℚ} {i j k : I} {x y z : Z}

theorem mem_live : z ∈ Live S i ↔ z ∈ lower S ∧ z i ≠ 1 := mem_filter

theorem bool_opp (b : Bool) : (!b) ≠ b := by cases b <;> decide

theorem support_one (f : z i ≠ 1) (g : ∀ j, j ≠ i → z j = 1) : supp z = {i} := by
  ext j
  rw [mem_supp,mem_singleton]
  exact ⟨fun d => by by_contra n; exact d (g _ n),fun e => e.symm ▸ f⟩

theorem off_one (f : supp z = {i}) (d : j ≠ i) : z j = 1 := by
  by_contra t
  exact d (mem_singleton.mp (f ▸ (mem_supp _ _).mpr t : j ∈ ({i} : Sites)))

theorem support_two (f : z i ≠ 1) (g : z j ≠ 1)
    (w : ∀ k, k ≠ i → k ≠ j → z k = 1) : supp z = {i,j} := by
  ext k
  rw [mem_supp,mem_insert,mem_singleton]
  exact ⟨fun d => by by_contra! p; exact d (w k p.1 p.2),by rintro (rfl|rfl) <;> assumption⟩

theorem pair_closed {α : Type*} [DecidableEq α] {T : Finset α} {x y : α}
    (l : T.card ≤ 2) (m : x ∈ T) (p : y ∈ T) (d : x ≠ y) : T = {x,y} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset m (singleton_subset_iff.mpr p))
    (by simpa [d] using l)

variable (h : Zero S a)
include h

theorem Zero.opposite (m : x ∈ Live S i) (p : y ∈ Live S i) (d : x ≠ y) :
    x i ≠ y i := by
  obtain ⟨u,v⟩ := mem_live.mp m
  obtain ⟨q,r⟩ := mem_live.mp p
  rcases h.cases h.moderate i with e|e
  · have := active_count S i
    have := h.four
    unfold Tight at e
    exact (d (card_le_one.mp (show (Live S i).card ≤ 1 by unfold Live; omega) x m y p)).elim
  intro t
  exact d (card_le_one.mp (h.both h.moderate e _ r).le x (mem_filter.mpr ⟨u,t⟩)
    y (mem_filter.mpr ⟨q,rfl⟩))

theorem Zero.opposite_bit (m : x ∈ Live S i) (p : y ∈ Live S i) (d : x ≠ y) :
    readAt x i ≠ readAt y i :=
  fun e => h.opposite m p d ((same_read (mem_live.mp m).2 (mem_live.mp p).2).mp e)

theorem Zero.second (_m : z ∈ Live S i) (n : j ≠ i) (d : z j ≠ 1) :
    ∃ y ∈ Live S i, z ≠ y := by
  obtain ⟨y,p,q⟩ := h.cover (fun k => !readAt z k) i
  exact ⟨y,p,fun e => bool_opp (readAt z j) (by subst y; exact q j n d)⟩

theorem Zero.restrict (m : z ∈ Live S i) (p : y ∈ Live S i) (e : z ≠ y)
    (n : j ≠ i) (d : z j ≠ 1) : ∀ k, k ≠ i → k ≠ j → y k = 1 := by
  intro k r t
  by_contra w
  let X : Point 4 := fun l => if l = j then !readAt z l else !readAt y l
  obtain ⟨u,v,q⟩ := h.cover X i
  rw [pair_closed (h.limit i).2 m p e,mem_insert,mem_singleton] at v
  rcases v with rfl|rfl
  · exact bool_opp (readAt u j) (by simpa [X] using q j n d)
  exact bool_opp (readAt u k) (by simpa [X,t] using q k r w)

theorem Zero.alternative (m : z ∈ Live S i) (n : j ≠ i) (d : z j ≠ 1) :
    (supp z = {i,j} ∧ ∃ y ∈ Live S i, z ≠ y ∧ supp y = {i,j}) ∨
    (∃ y ∈ Live S i, z ≠ y ∧ supp y = {i}) := by
  obtain ⟨y,p,e⟩ := h.second m n d
  have r := h.restrict m p e n d
  by_cases q : y j = 1
  · exact .inr ⟨y,p,e,support_one (mem_live.mp p).2 fun k v =>
      if t : k = j then t.symm ▸ q else r k v t⟩
  exact .inl ⟨support_two (mem_live.mp m).2 d (h.restrict p m e.symm n q),
    y,p,e,support_two (mem_live.mp p).2 q r⟩

end SignedFaces.Cube
