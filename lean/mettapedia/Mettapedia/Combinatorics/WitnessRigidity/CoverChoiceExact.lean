import Mettapedia.Combinatorics.WitnessRigidity.CoverChoiceLower

/-!
# Choice is governed exactly by the minimum representative count

The lower bound permits all monotone predicates. The upper bound
requires only feasibility tests on subpools of the menu.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoverChoice
open Finset Priced RoundCapacity
open scoped Classical

variable {X Y V W P : Type*} {n m k : ℕ} {s d t : Finset W}

variable {C : W → X → Prop} {H : Set X} {F : (Set X → Bool) → Prop}
  {allowed : Set X → Prop} {budget : List ℕ → Prop}

/-- Unknown menu presented to a protocol for ordinary witness search. -/
noncomputable def eligible (C : W → X → Prop) (d : Finset W) (U : Set X) :=
  d.filter (Live C U)

theorem read_pool (hd : d ⊆ s) {f : Finset W → Bool} (h : Tests id f) :
    Pool C s (fun U => f (eligible C d U)) := by
  obtain ⟨i, e⟩ := h
  refine ⟨d ∩ i, inter_subset_left.trans hd, fun U => ?_⟩
  dsimp only
  rw [e, answer_iff]
  constructor
  · rintro ⟨w, hw, hi⟩
    exact ⟨w, mem_inter.mpr ⟨(mem_filter.mp hw).1, hi⟩, (mem_filter.mp hw).2⟩
  rintro ⟨w, hw, live⟩
  exact ⟨w, mem_filter.mpr ⟨(mem_inter.mp hw).1, live⟩, (mem_inter.mp hw).2⟩

theorem transfer (hd : d ⊆ s) (rep : Represents C s d) {U : Set X} {v : Option W}
    (h : Correct (eligible C d U) d v) : Good C s U v := by
  cases v with
  | none =>
    rintro ⟨w, hw, x, hx, ok⟩
    obtain ⟨u, hu, yes⟩ := rep w hw x ok
    exact h ⟨u, mem_filter.mpr ⟨hu, x, hx, yes⟩, hu⟩
  | some w => exact ⟨hd h.2, (mem_filter.mp h.1).2⟩

theorem sufficient (inc : ∀ f, Pool C s f → F f)
    (h : ∃ b, budget b ∧ ∃ t ⊆ s, Represents C s t ∧ t.card < capacity b) :
    Selects C s F allowed budget := by
  obtain ⟨b, hb, d, hd, rep, bound⟩ := h
  obtain ⟨p, use, ok⟩ := RoundCapacity.sufficient (A := id)
    (fun t _ => ⟨t, rfl⟩) b bound
  refine ⟨p.pull (eligible C d), use.pull _ (fun f hf => inc _ (read_pool hd hf)), fun U _ => ?_⟩
  rw [Protocol.pull_path, Protocol.pull_output, (ok _).2]
  exact ⟨transfer hd rep (ok _).1, hb⟩

theorem selects_iff (mono : ∀ f, F f → MonotoneBit f) (inc : ∀ f, Pool C s f → F f)
    (detect : Detects C s H) (available : ∀ d ⊆ s, allowed (probe C s H d)) :
    Selects C s F allowed budget ↔
      ∃ b, budget b ∧ ∃ t ⊆ s, Represents C s t ∧ t.card < capacity b :=
  ⟨necessary mono detect available, sufficient inc⟩

theorem finite_iff (mono : ∀ f, F f → MonotoneBit f) (inc : ∀ f, Pool C s f → F f)
    (allowedFinite : ∀ U : Set X, U.Finite → allowed U) :
    Selects C s F allowed budget ↔
      ∃ b, budget b ∧ ∃ t ⊆ s, Represents C s t ∧ t.card < capacity b := by
  obtain ⟨h, _, detect⟩ := finite_detection C s
  exact selects_iff mono inc detect
    (fun _ _ => allowedFinite _ ((finite_toSet h).subset Set.inter_subset_left))

end Mettapedia.Combinatorics.WitnessRigidity.CoverChoice
