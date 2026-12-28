import Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection

/-!
# Optimal reread overhead and composition of projections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
open Finset CrossRead
open scoped Classical

noncomputable section

namespace Wiring

variable {I J K : Type*} (p : Wiring I J) (q : Wiring J K)

def support (p : Wiring I J) (u : Finset J) : Finset I :=
  eraseNone (u.image p.tap)

theorem mem_support (u : Finset J) (i : I) :
    i ∈ p.support u ↔ ∃ j ∈ u, p.tap j = some i := by
  simp [support]

theorem support_trace (h : List J) :
    p.support h.toFinset = (p.trace h).toFinset := by
  ext
  simp [mem_support, trace, List.mem_filterMap]

theorem support_comp (u : Finset K) :
    (p.comp q).support u = p.support (q.support u) := by
  suffices ∀ h : List K, (p.comp q).support h.toFinset = p.support (q.support h.toFinset) by
    simpa using this u.toList
  intro h
  rw [support_trace, support_trace, support_trace, trace_comp]

theorem account (u : Finset J) :
    (p.support u).card + p.duplicates u = (p.active u).card := by
  have he := p.count u.toList
  rw [← support_trace, toList_toFinset] at he
  exact he

theorem mem_active (u : Finset J) (j : J) :
    j ∈ p.active u ↔ j ∈ u ∧ p.tap j ≠ none := mem_filter

theorem support_active (u : Finset K) :
    q.support ((p.comp q).active u) = p.active (q.support u) := by
  ext j
  simp only [mem_support, mem_active]
  simp only [comp]
  constructor
  · rintro ⟨k,⟨hk,he⟩,hj⟩
    rw [hj] at he
    exact ⟨⟨k,hk,hj⟩,he⟩
  · rintro ⟨⟨k,hk,hj⟩,he⟩
    exact ⟨k,⟨hk,by rw [hj]; exact he⟩,hj⟩

theorem active_comp (u : Finset K) :
    q.active ((p.comp q).active u) = (p.comp q).active u := by
  ext k
  simp only [mem_active]
  change ((k ∈ u ∧ (q.tap k).bind p.tap ≠ none) ∧ q.tap k ≠ none) ↔ _
  refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
  intro hk
  exact h.2 (by simp [comp, hk])

/-- Only duplications of surviving addresses are charged at the first step. -/
theorem duplicates_comp (u : Finset K) :
    (p.comp q).duplicates u =
      q.duplicates ((p.comp q).active u) + p.duplicates (q.support u) := by
  have h := q.account ((p.comp q).active u)
  rw [support_active, active_comp] at h
  have h' := (p.comp q).account u
  rw [support_comp] at h'
  have := p.account (q.support u)
  omega

theorem overhead {h : List J} {u : Finset J} (hu : h.toFinset ⊆ u) :
    repeats (p.trace h) ≤ repeats h + p.duplicates u := by
  have := p.conservation h
  have := p.duplicates_mono hu
  omega

theorem attained (u : Finset J) :
    repeats u.toList = 0 ∧ repeats (p.trace u.toList) = p.duplicates u := by
  have he := p.conservation u.toList
  have hs : repeats (p.silent u.toList) = 0 := by
    have hn : (p.silent u.toList).Nodup := (nodup_toList u).filter _
    rw [repeats, List.toFinset_card_of_nodup hn, Nat.sub_self]
  have hr : repeats u.toList = 0 := by simp [repeats]
  rw [hs, hr, toList_toFinset, zero_add, add_zero] at he
  exact ⟨hr,he⟩

theorem optimal (u : Finset J) (r : ℕ) :
    (∀ h : List J, h.toFinset ⊆ u → repeats (p.trace h) ≤ repeats h + r) ↔
      p.duplicates u ≤ r := by
  constructor
  · intro ht
    have hh := ht u.toList (by simp)
    rwa [(p.attained u).1, (p.attained u).2, zero_add] at hh
  · exact fun hr _ hu => (p.overhead hu).trans (Nat.add_le_add_left hr _)

/-- It is enough to test equality of addresses on the part observable in a run. -/
def Separate (p : Wiring I J) (u : Finset J) :=
  ∀ j ∈ u, ∀ k ∈ u, ∀ i, p.tap j = some i → p.tap k = some i → j = k

theorem duplicates_zero (u : Finset J) :
    p.duplicates u = 0 ↔ p.Separate u := by
  have hcard := card_image_le (f := p.tap) (s := p.active u)
  rw [duplicates, Nat.sub_eq_zero_iff_le, show (p.active u).card ≤ ((p.active u).image p.tap).card ↔
    ((p.active u).image p.tap).card = (p.active u).card from ⟨le_antisymm hcard, fun e => e.ge⟩,
    card_image_iff]
  constructor
  · intro h j hj k hk i he he'
    apply h
    · exact mem_filter.mpr ⟨hj,by simp [he]⟩
    · exact mem_filter.mpr ⟨hk,by simp [he']⟩
    · exact he.trans he'.symm
  · intro h j hj k hk he
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hk,_⟩ := mem_filter.mp hk
    cases e : p.tap j with
    | none => exact (hj' e).elim
    | some i => exact h j hj k hk i e (he.symm.trans e)

theorem safe (u : Finset J) :
    (∀ h : List J, h.toFinset ⊆ u → repeats (p.trace h) ≤ repeats h) ↔
      p.Separate u := by
  simpa only [Nat.add_zero, Nat.le_zero, p.duplicates_zero] using p.optimal u 0

end Wiring

end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
