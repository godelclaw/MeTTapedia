import Mettapedia.GraphTheory.FourColor.PortTangleKempeClassCounting
import Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction

/-! # Saturated-region histories refine to current component switches

A finite saturated selection is a union of actual maximal components.
Switch one chosen component, remove it from the remaining selection and
continue. The selected-pair web is unchanged by each switch. This turns
every region history into a finite history of single current components,
including components without boundary contacts.
-/
namespace Mettapedia.GraphTheory.FourColor.PortTangleKempeAtomicHistory

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeHistory PortTangleKempeClassCounting
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
universe u
variable {V I P : Type u} (T : PortTangle V I P)

/-- Each step switches the maximal current bichromatic component through
an active dart. No boundary contact is required. -/
inductive AtomicHistory : Coloring T → Coloring T → Prop
  | nil (c : Coloring T) : AtomicHistory c c
  | step {first current : Coloring T} (previous : AtomicHistory first current)
      (pair : TaitColorPair) (root : I ⊕ P) (active : pairActiveDart current pair root) :
      AtomicHistory first (componentSwitch T current pair root)

theorem AtomicHistory.trans {a b c : Coloring T} (h : AtomicHistory T a b) (k : AtomicHistory T b c) :
    AtomicHistory T a c := by
  induction k with
  | nil => exact h
  | step _ pair root active ih => exact .step ih pair root active

theorem AtomicHistory.toHistory {a b : Coloring T} (h : AtomicHistory T a b) : History T a b := by
  induction h with
  | nil => exact .nil _
  | step _ pair root active ih => exact ih.trans _ (componentSwitch_history T _ pair root)

variable [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

/-- Remove one whole current component from a region. The remaining
region is still saturated after that first component has been switched. -/
theorem remaining_region (c : Coloring T) (pair : TaitColorPair) (s : Finset (I ⊕ P))
    (region : KempeRegion T c pair (fun d => d∈s)) (root : I ⊕ P) :
    KempeRegion T (componentSwitch T c pair root) pair
      (fun d => d ∈ s.filter (fun d => ¬chosen T c pair root d)) := by
  let k := chosen_region T c pair root
  have old : KempeRegion T c pair (fun d => d∈s ∧ ¬chosen T c pair root d) := {
    active := fun d h => region.active d h.1
    alpha_closed := fun i => and_congr (region.alpha_closed i) (not_congr (k.alpha_closed i))
    vertex_closed := fun d e hd he same => and_congr
      (region.vertex_closed d e hd he same) (not_congr (k.vertex_closed d e hd he same)) }
  refine ⟨?_,?_,?_⟩
  · intro d h
    apply (pairActiveDart_switchRegion_iff T c pair _ k d).mpr
    exact old.active d (Finset.mem_filter.mp h)
  · intro i
    simpa only [Finset.mem_filter] using old.alpha_closed i
  · intro d e hd he same
    have da := (pairActiveDart_switchRegion_iff T c pair _ k d).mp hd
    have ea := (pairActiveDart_switchRegion_iff T c pair _ k e).mp he
    simpa only [Finset.mem_filter] using old.vertex_closed d e da ea same

theorem finset_switch_atomic (pair : TaitColorPair) : ∀ (s : Finset (I ⊕ P)) (c : Coloring T)
    (region : KempeRegion T c pair (fun d => d∈s)),
    AtomicHistory T c (switchRegion T c pair (fun d => d∈s) region) := by
  have key : ∀ n : Nat, ∀ (s : Finset (I ⊕ P)), s.card=n → ∀ (c : Coloring T)
      (region : KempeRegion T c pair (fun d => d∈s)),
      AtomicHistory T c (switchRegion T c pair (fun d => d∈s) region) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s size c region
      by_cases empty : s=∅
      · subst s
        have same : switchRegion T c pair (fun d => d∈(∅ : Finset (I⊕P))) region = c := by
          apply Coloring.ext'
          funext d
          simp only [switchRegion,Finset.notMem_empty,ite_false]
        rw [same]
        exact .nil _
      · obtain ⟨root,member⟩ := Finset.nonempty_iff_ne_empty.mpr empty
        have active := region.active root member
        have contained (d : I⊕P) (h : chosen T c pair root d) : d∈s :=
          (PortTangleKempeRestriction.selected_iff_of_connected region h.2).mp member
        let rest := s.filter (fun d => ¬chosen T c pair root d)
        have rootChosen : chosen T c pair root root := ⟨active,Relation.EqvGen.refl _⟩
        have smaller : rest.card < n := by
          have sub : rest ⊆ s := Finset.filter_subset _ _
          have notEqual : rest ≠ s := by
            intro eq
            have kept : root∈rest := eq.symm ▸ member
            exact (Finset.mem_filter.mp kept).2 rootChosen
          have proper : rest ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨sub,notEqual⟩
          simpa only [size] using Finset.card_lt_card proper
        let next := componentSwitch T c pair root
        let r := remaining_region T c pair s region root
        have tail := ih rest.card smaller rest rfl next r
        have same : switchRegion T next pair (fun d => d∈rest) r =
            switchRegion T c pair (fun d => d∈s) region := by
          apply Coloring.ext'
          funext d
          by_cases chosen : PortTangleKempeClassCounting.chosen T c pair root d
          · have present := contained d chosen
            simp only [next,componentSwitch,switchRegion,rest,Finset.mem_filter,present,chosen,
              not_true_eq_false,true_and,ite_false,ite_true]
          · by_cases present : d∈s <;>
              simp only [next,componentSwitch,switchRegion,rest,Finset.mem_filter,present,chosen,
                not_false_eq_true,and_true,false_and,ite_false,ite_true]
        have first : AtomicHistory T c next := .step (.nil c) pair root active
        rw [← same]
        exact first.trans _ tail
  intro s c region
  exact key s.card s rfl c region

/-- Every region switch is a finite sequence of actual maximal-component
switches from exactly the same complete starting field. -/
theorem switch_atomic (c : Coloring T) (pair : TaitColorPair) (selected : I ⊕ P → Prop)
    [DecidablePred selected] (region : KempeRegion T c pair selected) :
    AtomicHistory T c (switchRegion T c pair selected region) := by
  let s := Finset.univ.filter selected
  have same : (fun d => d∈s)=selected := by funext d;exact propext (by simp [s])
  have r : KempeRegion T c pair (fun d => d∈s) := same.symm ▸ region
  have history := finset_switch_atomic T pair s c r
  simpa only [same] using history

theorem History.toAtomic {a b : Coloring T} (h : History T a b) : AtomicHistory T a b := by
  induction h with
  | nil => exact .nil _
  | step _ pair selected region ih => exact ih.trans _ (switch_atomic T _ pair selected region)

end
end Mettapedia.GraphTheory.FourColor.PortTangleKempeAtomicHistory
