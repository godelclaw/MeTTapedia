import Mettapedia.Combinatorics.WitnessRigidity.BudgetTransportReads
import Mettapedia.Combinatorics.WitnessRigidity.PricedPeeling

/-!
# Recovering an actual witness

The unknown input may be any subset of the universe. A successful answer
is a member of its intersection with the target, or none exactly for an
empty intersection. Replies to old tests say only whether they are hit.

Discard tests extending outside the target and peel the rows of the
target using the remaining incidence relation. Empty core is equivalent
to extraction, even with unlimited local computation. Whenever possible,
a fixed list of exactly one query per target element suffices and is
optimal among fixed lists.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset Disclosure
open scoped Classical
variable {W I : Type*} {A : I → Finset W} {a s d t : Finset W}

def Correct (s a : Finset W) : Option W → Prop
  | none => ¬ Hit s a
  | some w => w ∈ s ∧ w ∈ a

def Extracts (A : I → Finset W) (t a : Finset W) (f : (I → Bool) → Option W) :=
  ∀ s ⊆ t, Correct s a (f (answer A s))

def Inside (A : I → Finset W) (a : Finset W) (w : W) (i : I) :=
  w ∈ A i ∧ A i ⊆ a

/-- Fill the complement of the target. All queries extending outside the
target now have constant answer. Deleting a member of a stopping set is
invisible even to the complete family of remaining tests. -/
theorem stopping_erase (sub : ∀ i, A i ⊆ t)
    (stop : Stopping (Inside A a) d) {w : W} (hw : w ∈ a) :
    answer A ((t \ a) ∪ d) = answer A (((t \ a) ∪ d).erase w) := by
  funext i
  rw [Bool.eq_iff_iff, answer_iff, answer_iff]
  constructor
  · rintro ⟨v, hv, e⟩
    by_cases ne : v = w
    · subst v
      by_cases good : A i ⊆ a
      · have wd := (mem_union.mp hv).resolve_left fun h => (mem_sdiff.mp h).2 hw
        obtain ⟨u, hu, ⟨h, _⟩, neq⟩ :=
          stopping_iff.mp stop w wd i ⟨e,good⟩
        exact ⟨u, mem_erase.mpr ⟨neq, mem_union_right _ hu⟩, h⟩
      · obtain ⟨u, hu, bad⟩ := Finset.not_subset.mp good
        exact ⟨u, mem_erase.mpr ⟨fun eq => bad (eq.symm ▸ hw),
          mem_union_left _ (mem_sdiff.mpr ⟨sub i hu, bad⟩)⟩, hu⟩
    · exact ⟨v, mem_erase.mpr ⟨ne, hv⟩, e⟩
  · rintro ⟨v, hv, e⟩
    exact ⟨v, (mem_erase.mp hv).2, e⟩

theorem Extracts.empty_core (sub : ∀ i, A i ⊆ t) (ha : a ⊆ t)
    {f : (I → Bool) → Option W} (h : Extracts A t a f) :
    core (Inside A a) a = ∅ := by
  apply core_empty_iff.mpr
  intro d hd stop
  by_contra ne
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr ne
  have ht : (t \ a) ∪ d ⊆ t := union_subset sdiff_subset (hd.trans ha)
  have ok := h _ ht
  cases eq : f (answer A ((t \ a) ∪ d)) with
  | none =>
    rw [eq] at ok
    exact ok ⟨v, mem_union_right _ hv, hd hv⟩
  | some w =>
    rw [eq] at ok
    have e := stopping_erase sub stop (w := w) ok.2
    have fail := h _ ((erase_subset w _).trans ht)
    rw [← e, eq] at fail
    exact notMem_erase _ _ fail.1

theorem exposure (h : core (Inside A a) a = ∅) (hd : d ⊆ a) (ne : d.Nonempty) :
    ∃ w ∈ d, Exposed (Inside A a) d w := by
  by_contra! e
  have stop : Stopping (Inside A a) d :=
    Subset.antisymm step_subset fun w hw => mem_step.mpr ⟨hw, e w hw⟩
  exact ne.ne_empty (core_empty_iff.mp h d hd stop)

/-- A fixed sequence of queries works. With a positive answer to the
first query, ignore the later outputs. The later reads are still made. -/
theorem extract_list (h : core (Inside A a) a = ∅) (hd : d ⊆ a) :
    ∃ (p : Strategy I (Option W)) (l : List I), l.length = d.card ∧
      (∀ g, (p.run g).1 = l) ∧
      ∀ s : Finset W, (∀ v ∈ s, v ∈ a → v ∈ d) → Correct s a (p.run (answer A s)).2 := by
  induction d using Finset.strongInductionOn with
  | _ d ih =>
    rcases d.eq_empty_or_nonempty with rfl | ne
    · refine ⟨.stop none, [], rfl, fun _ => rfl, fun s hs => ?_⟩
      exact fun ⟨w, hw, e⟩ => notMem_empty w (hs w hw e)
    obtain ⟨w, hw, i, ⟨has, sub⟩, unique⟩ := exposure h hd ne
    obtain ⟨p, l, card, trace, ok⟩ := ih (d.erase w) (erase_ssubset hw)
      ((erase_subset _ _).trans hd)
    refine ⟨.ask i fun b => p.bind fun r => .stop (if b then some w else r), i :: l,
      ?_, ?_, fun s hs => ?_⟩
    · rw [List.length_cons, card, card_erase_add_one hw]
    · intro g
      simp [Strategy.run, Strategy.run_bind, trace]
    · simp only [Strategy.run, Strategy.run_bind]
      split
      · rename_i yes
        obtain ⟨v, hv, e⟩ := answer_iff.mp yes
        have eq := unique v (hs v hv (sub e)) ⟨e, sub⟩
        exact ⟨eq ▸ hv, hd hw⟩
      · rename_i no
        refine ok s fun v hv ha => mem_erase.mpr ⟨?_, hs v hv ha⟩
        rintro rfl
        exact no (answer_iff.mpr ⟨v, hv, has⟩)

theorem extraction_iff (sub : ∀ i, A i ⊆ t) (ha : a ⊆ t) :
    (∃ f, Extracts A t a f) ↔ core (Inside A a) a = ∅ := by
  constructor
  · rintro ⟨f, h⟩
    exact h.empty_core sub ha
  · intro h
    obtain ⟨p, _, _, _, ok⟩ := extract_list h (Subset.refl a)
    exact ⟨fun g => (p.run g).2, fun s _ => ok s (fun _ _ e => e)⟩

theorem extraction_triangle (sub : ∀ i, A i ⊆ t) (ha : a ⊆ t) :
    (∃ f, Extracts A t a f) ↔ Triangular (Inside A a) a a.card := by
  rw [extraction_iff sub ha, triangular_core_iff]
  constructor
  · exact fun h => ⟨a, Subset.refl _, rfl, h⟩
  · rintro ⟨d, hd, card, h⟩
    rwa [eq_of_subset_of_card_le hd card.ge] at h

theorem Extracts.card_le [Fintype I] (sub : ∀ i, A i ⊆ t) (ha : a ⊆ t)
    {f : (I → Bool) → Option W} (h : Extracts A t a f) : a.card ≤ Fintype.card I := by
  obtain ⟨w, x, mat⟩ := (extraction_triangle sub ha).mp ⟨f, h⟩
  simpa using Fintype.card_le_of_injective x (mat.columns le_total)

/-- Even if the order of the reads can depend on previous replies, any fixed
pool containing every query used on valid inputs must be this large. -/
theorem pool_lower (sub : ∀ i, A i ⊆ t) (ha : a ⊆ t)
    {p : Strategy I (Option W)} (ok : Extracts A t a (fun g => (p.run g).2))
    (pool : Finset I) (all : ∀ s ⊆ t, ∀ i ∈ (p.run (answer A s)).1, i ∈ pool) :
    a.card ≤ pool.card := by
  let B : ↥pool → Finset W := fun i => A i
  let pad (g : ↥pool → Bool) (i : I) := if h : i ∈ pool then g ⟨i,h⟩ else false
  have h : Extracts B t a (fun g => (p.run (pad g)).2) := by
    intro s hs
    have e : p.run (answer A s) = p.run (pad (answer B s)) := by
      refine p.agree _ _ fun i hi => ?_
      simp only [pad, dite_eq_left (all s hs i hi)]
      rfl
    change Correct s a (p.run (pad (answer B s))).2
    rw [← e]
    exact ok s hs
  simpa using h.card_le (A := B) (fun i => sub i) ha

theorem fixed_reads_iff (sub : ∀ i, A i ⊆ t) (ha : a ⊆ t) (r : ℕ) :
    (∃ (p : Strategy I (Option W)) (l : List I), l.length ≤ r ∧
      (∀ s ⊆ t, (p.run (answer A s)).1 = l) ∧ Extracts A t a (fun g => (p.run g).2)) ↔
      core (Inside A a) a = ∅ ∧ a.card ≤ r := by
  constructor
  · rintro ⟨p, l, le, trace, ok⟩
    refine ⟨ok.empty_core sub ha, (pool_lower sub ha (p := p) ok l.toFinset ?_).trans
      (l.toFinset_card_le.trans le)⟩
    intro s hs i hi
    rw [trace s hs] at hi
    exact List.mem_toFinset.mpr hi
  · rintro ⟨h, le⟩
    obtain ⟨p, l, card, trace, ok⟩ := extract_list h (Subset.refl a)
    exact ⟨p, l, card.trans_le le, fun _ _ => trace _, fun s _ => ok s (fun _ _ e => e)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Priced
