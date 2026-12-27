import Mettapedia.Combinatorics.WitnessRigidity.CoverChoiceResidual

/-!
# A small family of inputs suffices for the lower bound

Choose a set H of requests that detects every failure of representation.
The adversary needs only the intersections of H with the residual
request sets. The total price is charged on one of these inputs.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoverChoice
open Finset Priced RoundCapacity
open scoped Classical

variable {X Y V W P : Type*} {n m k : ℕ} {s d t : Finset W}

variable {C : W → X → Prop} {H : Set X}

/-- A test family that detects failure even for overlapping offers. -/
def Detects (C : W → X → Prop) (s : Finset W) (H : Set X) :=
  ∀ d ⊆ s, ¬Represents C s d → ∃ w ∈ s, ∃ x ∈ H, C w x ∧ ∀ v ∈ d, ¬C v x

theorem detects_all (C : W → X → Prop) (s : Finset W) : Detects C s Set.univ := by
  intro d _ fail
  unfold Represents at fail
  push Not at fail
  obtain ⟨w, hw, x, ok, no⟩ := fail
  exact ⟨w, hw, x, Set.mem_univ _, ok, no⟩

/-- There is a test family with at most one request per failing subpool. -/
theorem finite_detection (C : W → X → Prop) (s : Finset W) :
    ∃ h : Finset X, h.card ≤ 2 ^ s.card ∧ Detects C s (h : Set X) := by
  let D := s.powerset.filter fun d => ¬Represents C s d
  have pick : ∀ d ∈ D, ∃ x, (∃ w ∈ s, C w x) ∧ ∀ v ∈ d, ¬C v x := by
    intro d hd
    obtain ⟨sub, bad⟩ := mem_filter.mp hd
    obtain ⟨w, hw, x, _, ok, no⟩ := detects_all C s d (mem_powerset.mp sub) bad
    exact ⟨x, ⟨w, hw, ok⟩, no⟩
  let f : D → X := fun d => (pick d d.2).choose
  refine ⟨D.attach.image f, ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_attach, ← card_powerset]
    exact card_le_card (filter_subset _ _)
  · intro d sub bad
    have mem : d ∈ D := mem_filter.mpr ⟨mem_powerset.mpr sub, bad⟩
    obtain ⟨⟨w, hw, ok⟩, no⟩ := (pick d mem).choose_spec
    exact ⟨w, hw, f ⟨d,mem⟩, mem_image_of_mem f (mem_attach _ _), ok, no⟩

def probe (C : W → X → Prop) (s : Finset W) (H : Set X) (d : Finset W) :=
  H ∩ residual C s d

theorem probe_increasing {f : Set X → Bool} (h : MonotoneBit f) :
    Increasing (fun d => f (probe C s H d)) :=
  fun _ _ sub => h _ _ (Set.inter_subset_inter_right _ (residual_mono _ _ sub))

theorem probe_spoil (detect : Detects C s H)
    (bound : ∀ d ⊆ s, Represents C s d → n ≤ d.card)
    (d : Finset W) (i : ℕ) (lt : i < n) (hd : (deletion W).near s i d) (v : Option W) :
    ∃ y, (deletion W).near d 1 y ∧ ¬Good C s (probe C s H y) v := by
  cases v with
  | none =>
    have fail : ¬Represents C s (s \ d) := by
      intro rep
      have le := bound _ sdiff_subset rep
      rw [card_sdiff_of_subset hd.1] at le
      have := hd.2
      omega
    obtain ⟨w, hw, x, hx, ok, no⟩ := detect _ sdiff_subset fail
    refine ⟨d, (deletion W).refl d 1, fun h => h ⟨w, hw, x, ⟨hx, ?_⟩, ok⟩⟩
    intro u hu cu
    by_contra ne
    exact no u (mem_sdiff.mpr ⟨hu, ne⟩) cu
  | some w =>
    refine ⟨d.erase w, ⟨erase_subset w d, ?_⟩, ?_⟩
    · by_cases hw : w ∈ d
      · rw [card_erase_of_mem hw]; omega
      · rw [erase_eq_of_notMem hw]; omega
    · rintro ⟨hw, x, hx, cx⟩
      exact notMem_erase w d (hx.2 w hw cx)

theorem minimum (C : W → X → Prop) (s : Finset W) :
    ∃ d ⊆ s, Represents C s d ∧ ∀ t ⊆ s, Represents C s t → d.card ≤ t.card := by
  let D := s.powerset.filter (Represents C s)
  have ne : D.Nonempty := ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    fun w hw _ ok => ⟨w, hw, ok⟩⟩⟩
  obtain ⟨d, mem, best⟩ := exists_min_image D Finset.card ne
  obtain ⟨hd, good⟩ := mem_filter.mp mem
  exact ⟨d, mem_powerset.mp hd, good,
    fun t sub rep => best t (mem_filter.mpr ⟨mem_powerset.mpr sub, rep⟩)⟩

/-- Only variation of replies after restriction to the probe inputs
matters. This condition permits arbitrary behaviour off those inputs. -/
theorem local_lower (detect : Detects C s H) {p : Protocol (Set X) (Option W)}
    (bound : ∀ d ⊆ s, Represents C s d → n ≤ d.card)
    (valid : (p.pull (probe C s H)).Local (deletion W) (fun d => d ⊆ s))
    (ok : ∀ d ⊆ s, Good C s (probe C s H d) (p.output (probe C s H d))) :
    ∃ d ⊆ s, n < capacity (p.path (probe C s H d)) := by
  obtain ⟨d, hd, cost⟩ := hard_path_on valid s n
    (fun d => Good C s (probe C s H d)) (fun _ h => h.1)
    (fun d h => by rw [Protocol.pull_output]; exact ok d h.1) (probe_spoil detect bound)
  rw [Protocol.pull_path] at cost
  exact ⟨d, hd.1, cost⟩

theorem necessary {F : (Set X → Bool) → Prop} (mono : ∀ f, F f → MonotoneBit f)
    {allowed : Set X → Prop} (detect : Detects C s H)
    (available : ∀ d ⊆ s, allowed (probe C s H d))
    {budget : List ℕ → Prop} (h : Selects C s F allowed budget) :
    ∃ b, budget b ∧ ∃ t ⊆ s, Represents C s t ∧ t.card < capacity b := by
  obtain ⟨p, use, ok⟩ := h
  have read : Uses Increasing (p.pull (probe C s H)) :=
    use.pull _ (fun f hf => probe_increasing (mono f hf))
  obtain ⟨t, sub, good, best⟩ := minimum C s
  obtain ⟨d, hd, cost⟩ := local_lower detect best (read.valid.localize _)
    (fun d hd => (ok _ (available d hd)).1)
  exact ⟨_, (ok _ (available d hd)).2, t, sub, good, cost⟩

end Mettapedia.Combinatorics.WitnessRigidity.CoverChoice
