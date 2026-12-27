import Mettapedia.Combinatorics.WitnessRigidity.CubicTestLimits

/-!
# At minimum cost a pair has three distinct directions on each side
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

theorem Costs.succ {n : ℕ} (p : Costs s (a :: L))
    (min : ∀ t, Costs t L → n ≤ t.card) : n+1 ≤ s.card := by
  obtain ⟨i,hi⟩ := p.nonempty
  simpa using p.bound (singleton_subset_iff.mpr hi) (Kill.single _ _) min

theorem Costs.rigid {n : ℕ} (p : Costs s (a :: L))
    (min : ∀ t, Costs t L → n ≤ t.card) (tiny : s.card ≤ n+1) :
    Flat a s ∧ Set.InjOn a.height s := by
  have no (i) (hi : i ∈ s) (j) (hj : j ∈ s) (kill : Kill a {i,j}) : i = j := by
    by_contra ne
    have cap := p.bound (insert_subset hi (singleton_subset_iff.mpr hj)) kill min
    rw [card_insert_of_notMem (by simp [ne] : i ∉ ({j} : Finset I)),card_singleton] at cap
    omega
  constructor
  · intro i hi j hj
    by_contra ne
    exact ne (congrArg a.tag (no i hi j hj (Kill.cross ne)))
  intro i hi j hj same
  exact no i hi j hj ⟨_,a.shift (a.height j),by simp [same]⟩

theorem one (s : Finset I) (p : Costs s [a]) : 2 ≤ s.card :=
  p.succ (fun _ q => one_le_card.mpr q.nonempty)

theorem two (s : Finset I) (p : Costs s [a,b]) : 3 ≤ s.card := p.succ one

theorem pair (p : Costs s [a,b]) (tiny : s.card ≤ 3) :
    Flat a s ∧ Set.InjOn a.height s := p.rigid one tiny

theorem three (s : Finset I) (p : Costs s [a,b,c]) : 5 ≤ s.card := by
  by_contra! h
  obtain ⟨flat,inj⟩ := p.rigid two (by omega)
  have low := p.succ two
  have cap := a.cap s flat
  rw [card_image_of_injOn inj] at cap
  omega

theorem Costs.frequency (p : Costs s (a::L)) {n d : ℕ}
    (min : ∀ t, Costs t L → n ≤ t.card) (size : s.card ≤ n+d) (x : ℚ) :
    (fiber a s x).card ≤ d := by
  have le := p.bound (fiber_sub _ _ x) (Kill.level _ _ x) min
  omega

theorem outside (flat : Flat a t) (split : ¬Flat a s) (ne : t.Nonempty) :
    ∃ j ∈ s, j ∉ t ∧ ∀ i ∈ t, a.tag i ≠ a.tag j := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,hj,diff⟩ : ∃ j ∈ s, a.tag i ≠ a.tag j := by
    by_contra! h
    exact split (fun _ m _ b => (h _ m).symm.trans (h _ b))
  exact ⟨j,hj,fun m => diff (flat _ hi _ m),fun _ h e => diff ((flat _ hi _ h).trans e)⟩

theorem Kill.out (flat : Flat a t) (diff : ∀ i ∈ t, a.tag i ≠ a.tag j) (x : ℚ) :
    Kill a (insert j (fiber a t x)) := by
  rcases (fiber a t x).eq_empty_or_nonempty with nil | ⟨i,hi⟩
  · rw [nil]
    exact Kill.single _ _
  obtain ⟨hit,eq⟩ := mem_filter.mp hi
  rw [← eq]
  exact Kill.extra (diff i hit) flat hit

theorem Flat.freq (flat : Flat a t) (sub : t ⊆ s) (split : ¬Flat a s) {d : ℕ}
    (cap : ∀ u ⊆ s, Kill a u → u.card ≤ d+1) (x : ℚ) :
    (fiber a t x).card ≤ d := by
  rcases t.eq_empty_or_nonempty with rfl | ne
  · simp [fiber]
  obtain ⟨j,hj,no,diff⟩ := outside flat split ne
  have cmp := cap _ (insert_subset hj ((fiber_sub _ _ _).trans sub)) (Kill.out flat diff x)
  rw [card_insert_of_notMem (fun m => no (fiber_sub _ _ _ m))] at cmp
  omega

theorem Costs.max_flat (p : Costs s (a::L)) {n d : ℕ}
    (min : ∀ t, Costs t L → n ≤ t.card) (size : s.card ≤ n+d+1)
    (sub : t ⊆ s) (flat : Flat a t) (split : ¬Flat a s) : t.card ≤ 3*d := by
  refine flat.size (flat.freq sub split ?_)
  intro u inc kill
  have le := p.bound inc kill min
  omega

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
