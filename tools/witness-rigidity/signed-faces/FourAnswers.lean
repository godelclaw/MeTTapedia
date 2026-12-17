import FreeMarginals

/-!
# Four and five full rows

On a free pair the four answer patterns all occur. With five full
rows, at most one pair of them can have equal answers. Their weights
identify this pair uniquely, even if the free pair of columns changes.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

variable {S : Row} {a : Z → ℚ} {c : ℚ} {i j : I} {x y z : Z}

theorem ask_size {T : Row} (v : T.image (ask i j) = univ) (l : T.card ≤ 4) :
    Set.InjOn (ask i j) ↑T := by
  apply card_image_iff.mp
  apply le_antisymm card_image_le
  rw [v]
  exact l.trans (by decide)

theorem ask_proper (i j : I) : ({i,j} : Sites) ≠ univ := by
  obtain ⟨k,d,e⟩ := third i j (by decide)
  exact fun q => (show k ∉ ({i,j} : Sites) by simp [d,e]) (q.symm ▸ mem_univ k)

variable (h : Nine S a c)
include h

theorem Nine.score_ne (m : z ∈ top S) : score a z ≠ 0 :=
  mul_ne_zero (h.nonzero _ (mem_filter.mp m).1) (parity_ne (mem_filter.mp m).2)

theorem Nine.quarter (n : i ≠ j) (f : Free S {i,j}) (m : z ∈ top S)
    (u : ∀ t ∈ top S, ask i j t = ask i j z → t = z) : score a z * 4 = 1 := by
  have g := (mem_filter.mp m).2
  have e := h.marginal f (ask_proper i j) g
  have eq : cell S {i,j} z = {z} := by
    ext t
    rw [cell,mem_filter,mem_singleton]
    exact ⟨fun ⟨p,q⟩ => u _ p ((ask_cell i j g (mem_filter.mp p).2).mpr q),
      fun q => by subst t; exact ⟨m,fun _ _ => rfl⟩⟩
  rw [eq,sum_singleton,card_insert_of_notMem (by simpa using n),card_singleton] at e
  norm_num at e
  exact e

theorem Nine.four_pair (n : i ≠ j) (f : Free S {i,j}) (l : (top S).card ≤ 4) :
    ∀ z ∈ top S, score a z * 4 = 1 := fun _ m =>
  h.quarter n f m fun _ t => ask_size (h.ask_all n f) l t m

theorem Nine.five_pair (n : i ≠ j) (f : Free S {i,j}) (l : (top S).card = 5)
    (mx : x ∈ top S) (my : y ∈ top S) (ne : x ≠ y)
    (e : ask i j x = ask i j y) :
    ∀ z ∈ top S, score a z * 4 ≠ 1 ↔ z = x ∨ z = y := by
  have v : ((top S).erase y).image (ask i j) = univ := by
    rw [← h.ask_all n f]
    apply Subset.antisymm (image_mono _ (erase_subset _ _))
    intro t mt
    obtain ⟨w,m,rfl⟩ := mem_image.mp mt
    by_cases q : w = y
    · subst w; exact mem_image.mpr ⟨x,mem_erase.mpr ⟨ne,mx⟩,e⟩
    exact mem_image_of_mem _ (mem_erase.mpr ⟨q,m⟩)
  have g := ask_size v (by rw [card_erase_of_mem my,l])
  have u (t : Z) (m : t ∈ top S) (d : t ≠ y) (p : ask i j t = ask i j x) :
      t = x := g (mem_erase.mpr ⟨d,m⟩) (mem_erase.mpr ⟨ne,mx⟩) p
  have fx := (mem_filter.mp mx).2
  have eq : cell S {i,j} x = {x,y} := by
    ext t
    rw [cell,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨m,r⟩
      exact or_iff_not_imp_right.mpr fun d => u _ m d ((ask_cell i j fx (mem_filter.mp m).2).mpr r)
    rintro (rfl|rfl)
    · exact ⟨mx,fun _ _ => rfl⟩
    exact ⟨my,(ask_cell i j fx (mem_filter.mp my).2).mp e.symm⟩
  have w := h.marginal f (ask_proper i j) fx
  rw [eq,sum_insert (by simpa using ne),sum_singleton,card_insert_of_notMem (by simpa using n),
    card_singleton] at w
  norm_num at w
  intro z m
  constructor
  · intro r
    by_cases q : z = y
    · exact .inr q
    left
    by_contra b
    apply r (h.quarter n f m ?_)
    intro t mt p
    by_cases d : t = y
    · subst t
      exact (b (u z m q (p.symm.trans e.symm))).elim
    exact g (mem_erase.mpr ⟨d,mt⟩) (mem_erase.mpr ⟨q,m⟩) p
  rintro (rfl|rfl) t
  · exact h.score_ne my (by linarith)
  exact h.score_ne mx (by linarith)

theorem Nine.not_five (l : (top S).card = 5) (many : ∀ i, ∃ j, i ≠ j ∧ Free S {i,j}) :
    False := by
  have pair (i : I) :
      ∃ j, ∃ x ∈ top S, ∃ y ∈ top S, x ≠ y ∧ ask i j x = ask i j y ∧
        ∀ z ∈ top S, score a z * 4 ≠ 1 ↔ z = x ∨ z = y := by
    obtain ⟨j,n,f⟩ := many i
    obtain ⟨x,mx,y,my,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := top S) (t := univ) (by rw [l]; decide) (f := ask i j) (fun _ _ => mem_univ _)
    exact ⟨j,x,mx,y,my,ne,e,h.five_pair n f l mx my ne e⟩
  obtain ⟨_,x,mx,y,my,n,_,u⟩ := pair 0
  apply n
  funext i
  obtain ⟨j,z,mz,t,mt,_,e,v⟩ := pair i
  have same := (ask_cell i j (mem_filter.mp mt).2 (mem_filter.mp mz).2).mp e i (by simp)
  have xz := (v _ mx).mp ((u _ mx).mpr (.inl rfl))
  have yz := (v _ my).mp ((u _ my).mpr (.inr rfl))
  rcases xz with rfl|rfl <;> rcases yz with rfl|rfl <;> first | rfl | exact same | exact same.symm

end SignedFaces.Cube
