import MettapediaFourColor.KempeChromogramMatching
import MettapediaFourColor.KempeCupSplice
import Mathlib.Data.Finset.Card

/-!
# Switching a union of original exterior components

A Boolean boundary choice must be constant on each original component
and clear at every inactive port. Switching the selected components
retains the same accepted exterior chromogram. The proof removes one
whole selected component at each induction step and reuses the stable
single-component switching law.
-/

namespace FourColor.KempeComponentSwitch

open Color KempeCupSplice

variable {n : ℕ}

def flipSet (c : Fin n → Color) (selected : Finset (Fin n)) (i : Fin n) : Color :=
  if i ∈ selected then EdgePerm.e132 (c i) else c i

def flip (c : Fin n → Color) (choice : Fin n → Bool) (i : Fin n) : Color :=
  if choice i then EdgePerm.e132 (c i) else c i

/-- Any finite union of the retained original components can be switched. -/
theorem set_switch (c : Fin n → Color) (w : Chromogram)
    (accepted : matchg [] (List.ofFn c) w)
    (mate : Fin n → Fin n) (hinv : Function.Involutive mate)
    (fixed : ∀ i, mate i = i ↔ c i = c1)
    (stable : ∀ d : Fin n → Color, matchg [] (List.ofFn d) w →
      ∀ i, c i ≠ c1 → matchg []
        (List.ofFn (KempeIntervalRepair.switch d i (mate i))) w)
    (selected : Finset (Fin n))
    (closed : ∀ i ∈ selected, mate i ∈ selected)
    (active : ∀ i ∈ selected, c i ≠ c1) :
    matchg [] (List.ofFn (flipSet c selected)) w := by
  induction selected using Finset.strongInductionOn with
  | _ selected ih =>
    by_cases empty : selected = ∅
    · subst selected
      have same : flipSet c ∅ = c := by funext i; simp [flipSet]
      rwa [same]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have partner := closed i hi
    have distinct : mate i ≠ i := fun h => active i hi ((fixed i).mp h)
    let rest := (selected.erase i).erase (mate i)
    have subset : rest ⊆ selected :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have smaller : rest ⊂ selected := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset, ?_⟩
      intro h
      have : i ∈ rest := h.symm ▸ hi
      simp [rest] at this
    have rest_closed : ∀ j ∈ rest, mate j ∈ rest := by
      intro j hj
      have hj' := Finset.mem_erase.mp hj
      have hj'' := Finset.mem_erase.mp hj'.2
      refine Finset.mem_erase.mpr ⟨hinv.injective.ne hj''.1, ?_⟩
      refine Finset.mem_erase.mpr ⟨?_, closed j hj''.2⟩
      intro h
      have hh := congrArg mate h
      rw [hinv j] at hh
      exact hj'.1 hh
    have before := ih rest smaller rest_closed (fun j hj => active j (subset hj))
    have switched := stable (flipSet c rest) before i (active i hi)
    have readback : KempeIntervalRepair.switch (flipSet c rest) i (mate i) =
        flipSet c selected := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [KempeIntervalRepair.switch, flipSet, rest, hi]
      by_cases hm : j = mate i
      · subst j
        simp [KempeIntervalRepair.switch, flipSet, rest, partner]
      · simp [KempeIntervalRepair.switch, flipSet, rest, hj, hm]
    rwa [readback] at switched

/-- A coherent joint choice preserves the original accepted exterior. -/
theorem mask_switch (c : Fin n → Color) (w : Chromogram)
    (accepted : matchg [] (List.ofFn c) w)
    (mate : Fin n → Fin n) (hinv : Function.Involutive mate)
    (fixed : ∀ i, mate i = i ↔ c i = c1)
    (stable : ∀ d : Fin n → Color, matchg [] (List.ofFn d) w →
      ∀ i, c i ≠ c1 → matchg []
        (List.ofFn (KempeIntervalRepair.switch d i (mate i))) w)
    (choice : Fin n → Bool) (coherent : Coherent mate choice)
    (active : ∀ i, choice i = true → c i ≠ c1) :
    matchg [] (List.ofFn (flip c choice)) w := by
  let selected := Finset.univ.filter (fun i => choice i = true)
  have hs := set_switch c w accepted mate hinv fixed stable selected
    (by intro i hi; simpa [selected, coherent i] using hi)
    (by intro i hi; exact active i (Finset.mem_filter.mp hi).2)
  have same : flipSet c selected = flip c choice := by
    funext i
    simp [selected, flipSet, flip]
  rwa [same] at hs

end FourColor.KempeComponentSwitch
