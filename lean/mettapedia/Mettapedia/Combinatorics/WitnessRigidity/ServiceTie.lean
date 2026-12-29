import Mettapedia.Combinatorics.WitnessRigidity.ServicePath

/-!
# One new pair helps exactly across a strict threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}
variable {Y' : Type*} [Preorder Y'] {d' : X → Y'} {s' : Z → Y'}
variable {r' : X → ℚ} {w' : Z → ℚ}
variable {P : X → Z → ℚ} {k : ℚ}

theorem Profile.barrier (h : Profile d s r w) (he : Extends d s d' s')
    (h' : Profile d' s' r' w') (hk : 0 ≤ k)
    (Q : ℚ → Prop) (ho : ∀ a, k < a → Q a) (hc : ∀ a, Q a → k ≤ a)
    (ht : ∀ x z, d' x ≤ s' z → Q (r x) → Q (w z)) :
    excess w k ≤ excess w' k := by
  obtain ⟨P,ha⟩ := h.allocation
  let v := univ.filter (fun z => Q (w z))
  have hv : Closed P d' s' w k v := by
    refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _,ho _ (mem_filter.mp hz).2⟩,
      fun z hz => hc _ (mem_filter.mp hz).2,?_⟩
    rintro z hz t ⟨x,hx,hxt⟩
    have hu := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,ht _ _ hxt ((ha.active h hx).symm ▸ hu)⟩
  exact hv.bound ha he h' hk

theorem Profile.tie (h : Profile d s r w) (he : Extends d s d' s')
    (h' : Profile d' s' r' w') (hk : 0 ≤ k) (hl : excess w' k < excess w k) :
    (∃ x z, d' x ≤ s' z ∧ k < r x ∧ w z ≤ k) ∧
    (∃ x z, d' x ≤ s' z ∧ k ≤ r x ∧ w z < k) := by
  constructor
  · by_contra! hn
    exact hl.not_ge (h.barrier he h' hk (k < ·) (fun _ a => a) (fun _ a => a.le) hn)
  by_contra! hn
  exact hl.not_ge (h.barrier he h' hk (k ≤ ·) (fun _ a => a.le) (fun _ a => a) hn)

theorem Profile.single (h : Profile d s r w) (he : Extends d s d' s')
    (h' : Profile d' s' r' w') (hk : 0 ≤ k)
    {x : X} {z : Z} (hxz : d' x ≤ s' z)
    (hs : ∀ i j, d' i ≤ s' j → d i ≤ s j ∨ i = x ∧ j = z) :
    excess w' k < excess w k ↔ k < r x ∧ w z < k := by
  refine ⟨?_,fun ⟨hx,hz⟩ => h.decrease he h' hk hx hz hxz⟩
  intro hl
  obtain ⟨⟨a,b,hab,ha,hb⟩,⟨i,j,hij,hi,hj⟩⟩ := h.tie he h' hk hl
  obtain ⟨rfl,rfl⟩ := (hs a b hab).resolve_left (fun hh => ha.not_ge ((h.order _ _ hh).trans hb))
  obtain ⟨rfl,rfl⟩ := (hs i j hij).resolve_left (fun hh => hj.not_ge (hi.trans (h.order _ _ hh)))
  exact ⟨ha,hj⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
