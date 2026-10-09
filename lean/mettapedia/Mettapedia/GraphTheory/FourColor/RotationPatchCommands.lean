import Mettapedia.GraphTheory.FourColor.RotationPatchKempe

/-!
# Shared vertex commands are physical Kempe regions

A stage applies one fixed colour transposition at selected retained vertices.
Its output is a single field on the original edges. Agreement with that field
is the joint constraint: the two ends of an intact edge cannot choose different
updated colours. Every admitted stage preserves properness and is exactly a
saturated Kempe-region switch on the actual retained tangle.

The command choices are explicit inputs. This law verifies their interpretation;
it does not assert that a useful command sequence exists.
-/

namespace Mettapedia.GraphTheory.FourColor.RotationPatchCommands

open RotationPatchKempe GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTangleCommonKempeWeb

noncomputable section
universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem.{u,u,u} V E) (keep : V → Prop)

/-- All commands are checked against the same actual edge field. -/
def Admitted (before after : E → Color) (pair : TaitColorPair)
    (selected : V → Bool) : Prop :=
  ∀ d, keep (RS.vertOf d) → after (RS.edgeOf d) =
    if selected (RS.vertOf d) then
      Color.swap pair.colors.1 pair.colors.2 (before (RS.edgeOf d))
    else before (RS.edgeOf d)

private theorem swap_nonzero (pair : TaitColorPair) (c : Color) (hc : c ≠ 0) :
    Color.swap pair.colors.1 pair.colors.2 c ≠ 0 := by
  cases pair <;> revert c hc <;> decide +kernel

private theorem swap_changed_iff (pair : TaitColorPair) (c : Color) :
    c ≠ Color.swap pair.colors.1 pair.colors.2 c ↔ pairActiveColor pair c := by
  change c ≠ Color.swap pair.colors.1 pair.colors.2 c ↔
    c = pair.colors.1 ∨ c = pair.colors.2
  cases pair <;> revert c <;> decide +kernel

/-- The unchanged source stars need only be proper on the retained side. -/
theorem admitted_proper (before after : E → Color) (pair : TaitColorPair)
    (selected : V → Bool) (h : Admitted RS keep before after pair selected)
    (proper : LocalProper RS keep before) : LocalProper RS keep after := by
  constructor
  · intro d hd
    rw [h d hd]
    split
    · exact swap_nonzero pair _ (proper.1 d hd)
    · exact proper.1 d hd
  · intro d e hd hv hn
    have he : keep (RS.vertOf e) := hv ▸ hd
    rw [h d hd, h e he, ← hv]
    split
    · exact (Equiv.swap pair.colors.1 pair.colors.2).injective.ne
        (proper.2 d e hd hv hn)
    · exact proper.2 d e hd hv hn

/-- Changed edges retain one shared decision at both of their endpoints. -/
def changed (before after : E → Color) : E → Prop := fun e => before e ≠ after e

instance changed_decidable (before after : E → Color) :
    DecidablePred (changed before after) := fun e =>
  inferInstanceAs (Decidable (before e ≠ after e))

/-- On an active incidence, changing the edge is the vertex's selected bit. -/
theorem changed_at_active (before after : E → Color) (pair : TaitColorPair)
    (selected : V → Bool) (h : Admitted RS keep before after pair selected)
    (d : RS.D) (hd : keep (RS.vertOf d))
    (ha : pairActiveColor pair (before (RS.edgeOf d))) :
    changed before after (RS.edgeOf d) ↔ selected (RS.vertOf d) = true := by
  unfold changed
  rw [h d hd]
  cases hs : selected (RS.vertOf d) <;> simp [swap_changed_iff, ha]

/-- Every admitted choice is an actual saturated region, including its ports. -/
theorem admitted_region (before after : E → Color) (pair : TaitColorPair)
    (selected : V → Bool) (h : Admitted RS keep before after pair selected) :
    Region RS keep before pair (changed before after) := by
  constructor
  · intro d hd hm
    unfold changed at hm
    rw [h d hd] at hm
    cases hs : selected (RS.vertOf d) with
    | false => simp [hs] at hm
    | true => exact (swap_changed_iff pair _).mp (by simpa [hs] using hm)
  · intro d e hd hv ha hb
    have he : keep (RS.vertOf e) := hv ▸ hd
    rw [changed_at_active RS keep before after pair selected h d hd ha,
      changed_at_active RS keep before after pair selected h e he hb, hv]

/-- The reconstructed physical switch has exactly the declared output. -/
theorem admitted_switched (before after : E → Color) (pair : TaitColorPair)
    (selected : V → Bool) (h : Admitted RS keep before after pair selected)
    (d : RS.D) (hd : keep (RS.vertOf d)) :
    switched before pair (changed before after) (RS.edgeOf d) =
      after (RS.edgeOf d) := by
  by_cases he : changed before after (RS.edgeOf d)
  · rw [switched, ite_eq_left he]
    have hp := h d hd
    cases hs : selected (RS.vertOf d) with
    | false => simp [hs] at hp; exact False.elim (he hp.symm)
    | true => simpa [hs] using hp.symm
  · rw [switched, ite_eq_right he]
    exact not_not.mp he

/-- This is equality of actual tangle colourings, not port marginals. -/
theorem admitted_physical (before after : E → Color) (pair : TaitColorPair)
    (selected : V → Bool) (h : Admitted RS keep before after pair selected) :
    colouring RS keep after = switchRegion (tangle RS keep)
      (colouring RS keep before) pair
      (fun d => changed before after (RS.edgeOf (underlying RS keep d)))
      (region_common_web RS keep before pair _
        (admitted_region RS keep before after pair selected h)) := by
  rw [← colouring_switched RS keep before pair (changed before after)
    (admitted_region RS keep before after pair selected h)]
  apply GoertzelV24PortTangleGluing.PortTangle.Coloring.ext'
  funext d
  exact (admitted_switched RS keep before after pair selected h
    (underlying RS keep d) (underlying_outside RS keep d)).symm

/-- Successive stages share their intermediate field and retain proper stars. -/
theorem admitted_history_proper (fields : Nat → E → Color)
    (pairs : Nat → TaitColorPair) (selected : Nat → V → Bool)
    (proper : LocalProper RS keep (fields 0))
    (steps : ∀ n, Admitted RS keep (fields n) (fields (n+1)) (pairs n) (selected n))
    (n : Nat) : LocalProper RS keep (fields n) := by
  induction n with
  | zero => exact proper
  | succ n ih => exact admitted_proper RS keep _ _ _ _ (steps n) ih

/-- Complete locally proper stars give a genuine Tait colouring. -/
def colouringOfLocal (field : E → Color) (proper : LocalProper RS (fun _ => True) field) :
    RS.EdgeColoring Color where
  toFun := field
  map_rel' := by
    intro e f h
    obtain ⟨hn, v, he, hf⟩ := h
    obtain ⟨d, hd, hv⟩ := RS.mem_endpoints_iff.mp he
    obtain ⟨y, hy, hyv⟩ := RS.mem_endpoints_iff.mp hf
    have hde := RS.mem_dartsOn.mp hd
    have hye := RS.mem_dartsOn.mp hy
    rw [← hde, ← hye]
    exact proper.2 d y trivial (hv.trans hyv.symm)
      (fun hdy => hn (hde.symm.trans (hdy ▸ hye)))

theorem colouringOfLocal_tait (field : E → Color)
    (proper : LocalProper RS (fun _ => True) field) :
    RS.IsTaitEdgeColoring (colouringOfLocal RS field proper) := by
  intro e
  obtain ⟨d, hd⟩ := RS.dartsOn_nonempty e
  change field e ≠ 0
  rw [← RS.mem_dartsOn.mp hd]
  exact proper.1 d trivial

end
end Mettapedia.GraphTheory.FourColor.RotationPatchCommands
