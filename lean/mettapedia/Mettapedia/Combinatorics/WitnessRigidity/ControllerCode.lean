import Mettapedia.Combinatorics.WitnessRigidity.ControllerLower

/-!
# One dispensable bit of memory in every observation cell

Always mark the maximum of the cell as possible. On a nonempty population
this leaves the least active bit unchanged. If the mark is spurious, the
only extra unfinished successor it can produce is that same maximum.
The next encoding thus absorbs the extra possibility.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset
variable {I C : Type*} [LinearOrder I] {u s : Finset I}

def tops (u : Finset I) := u.filter fun i => ∀ j ∈ u, j ≤ i

theorem mem_tops {i : I} : i ∈ tops u ↔ i ∈ u ∧ ∀ j ∈ u, j ≤ i := mem_filter

theorem tops_eq (ne : u.Nonempty) : tops u = {u.max' ne} := by
  ext i
  simp only [tops,mem_filter,mem_singleton]
  constructor
  · exact fun ⟨mem,high⟩ => le_antisymm (le_max' _ _ mem) (high _ (max'_mem ..))
  · rintro rfl
    exact ⟨max'_mem ..,fun _ h => le_max' _ _ h⟩

def codes (u : Finset I) := u.powerset.filter (fun t => t.Nonempty ∧ tops u ⊆ t)

theorem code_count (u : Finset I) : (codes u).card = cellMemory u.card := by
  by_cases ne : u.Nonempty
  · let a := u.max' ne
    have mem : a ∈ u := max'_mem ..
    have eq : codes u = (u.erase a).powerset.image (insert a) := by
      ext t
      simp only [codes,mem_filter,mem_powerset,tops_eq ne,singleton_subset_iff,mem_image]
      constructor
      · rintro ⟨sub,_,inside⟩
        exact ⟨t.erase a,erase_subset_erase a sub,insert_erase inside⟩
      · rintro ⟨s,sub,rfl⟩
        exact ⟨insert_subset_iff.mpr ⟨mem,sub.trans (erase_subset ..)⟩,
          insert_nonempty ..,mem_insert_self ..⟩
    have inj : Set.InjOn (insert a) (↑(u.erase a).powerset : Set (Finset I)) := by
      intro t ht w hw equal
      have out (t : Finset I) (h : t ∈ (u.erase a).powerset) : a ∉ t :=
        fun ha => notMem_erase _ _ (mem_powerset.mp h ha)
      have := congrArg (fun s : Finset I => s.erase a) equal
      simpa [erase_insert (out t ht),erase_insert (out w hw)] using this
    rw [eq,card_image_of_injOn inj,card_powerset,card_erase_of_mem mem]
    simp [cellMemory,ne.ne_empty]
  rw [not_nonempty_iff_eq_empty.mp ne]
  simp [codes,cellMemory]

theorem packed (ne : s.Nonempty) (sub : s ⊆ u) : s ∪ tops u ∈ codes u :=
  mem_filter.mpr ⟨mem_powerset.mpr (union_subset sub (filter_subset _ _)),
    ne.mono subset_union_left,subset_union_right⟩

theorem packed_min (ne : s.Nonempty) (sub : s ⊆ u) :
    (s ∪ tops u).min' (ne.mono subset_union_left) = s.min' ne := by
  apply le_antisymm (min'_le _ _ (mem_union_left _ (min'_mem _ _)))
  apply le_min'
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact min'_le _ _ h
  exact (mem_filter.mp h).2 _ (sub (min'_mem _ _))

variable [Fintype I] [DecidableEq C] {o : I → C} {c : C}

/-- The two encodings update identically. This equality is needed only
on the real run, where the action belongs to the true population. -/
theorem packed_step {a : I} (sub : s ⊆ fibre o c) (ha : a ∈ s) (d : C) :
    advance (fibre o d) (s ∪ tops (fibre o c)) a ∪ tops (fibre o d) =
      advance (fibre o d) s a ∪ tops (fibre o d) := by
  ext y
  simp only [mem_union,mem_advance]
  constructor
  · rintro (⟨yd,x,hx,move⟩ | top)
    · rcases hx with real | extra
      · exact .inl ⟨yd,x,real,move⟩
      by_cases inside : x ∈ s
      · exact .inl ⟨yd,x,inside,move⟩
      obtain ⟨xc,high⟩ := mem_tops.mp extra
      have ax := high a (sub ha)
      have eq : y = x := by
        rcases move with ⟨_,eq⟩ | ⟨lt,_⟩ | ⟨e,_⟩
        · exact eq
        · exact (ax.not_gt lt).elim
        · exact (inside (e.symm ▸ ha)).elim
      subst y
      have same := (in_fibre.mp xc).symm.trans (in_fibre.mp yd)
      exact .inr (same ▸ extra)
    exact .inr top
  · rintro (⟨yd,x,hx,move⟩ | top)
    · exact .inl ⟨yd,x,.inl hx,move⟩
    exact .inr top

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
