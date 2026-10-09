import Mettapedia.GraphTheory.FourColor.ZigzagRingRewiring
import Mettapedia.GraphTheory.FourColor.TubeSlabEmbedding

/-!
# One-port rewiring on an actual embedded row

The lifting condition is interpreted on an actual rotation-system shore.
It characterizes extension with the specified old colouring retained, and
constructs a single compatible enlarged colouring. Exterior repair and
independent geometric supply remain separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.TubeSlab.ZigzagSlab

open ZigzagRing GoertzelV24RotationCutDartDecomposition

noncomputable section
universe u

variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {RS : RotationSystem.{u,u,u} V E} {k : Nat} [NeZero k] {inner : V → Prop}
  (S : ZigzagSlab RS k inner) (old : SideColoring RS inner)

/-- The actual retained incoming colours in their original ordered ports. -/
def rewiringInput : Fin k → Color := fun i => old.color (S.inPartner i).1

theorem rewiringInput_nonzero (i : Fin k) : S.rewiringInput old i ≠ 0 :=
  old.ne_zero _

/-- Exact extension criterion, with the same old colouring and every
original output observation retained. No new successful witness is assumed. -/
theorem reverse_reconstruction_iff :
    (∃ enlarged : SideColoring RS S.inner', S.restrict enlarged = old ∧
      ∀ i, enlarged.color (S.outPort i).1 =
        reverseShift k (S.rewiringInput old) i) ↔
    (∃ c : Color, ∀ i, S.rewiringInput old i = c) ∨
      CyclicProper k (S.rewiringInput old) := by
  rw [← reverse_step_iff k (S.rewiringInput old) (S.rewiringInput_nonzero old)]
  constructor
  · rintro ⟨enlarged, retained, outputs⟩
    refine ⟨S.ringColoring enlarged, S.ringColoring_isTait enlarged, ?_, ?_⟩
    · funext i
      change enlarged.color (S.slabDart (.inr (.inl i))) = old.color (S.inPartner i).1
      rw [← S.color_inPartnerDart' enlarged i]
      have h := congrArg (fun c : SideColoring RS inner => c.color (S.inPartner i).1)
        retained
      exact h
    · funext i
      exact outputs i
  · rintro ⟨row, proper, inputs, outputs⟩
    let enlarged := S.glueSideColoring old row (S.rewiringInput old)
      (fun _ => rfl) proper (fun i => congrFun inputs i)
    refine ⟨enlarged, ?_, ?_⟩
    · apply SideColoring.ext
      funext d
      exact S.glueSideColoring_inner old row (S.rewiringInput old)
        (fun _ => rfl) proper (fun i => congrFun inputs i) d
    · intro i
      exact (S.glueSideColoring_slab old row (S.rewiringInput old)
        (fun _ => rfl) proper (fun i => congrFun inputs i) (.inr (.inr i))).trans
          (congrFun outputs i)

/-- When unchanged extension is impossible, every actual extension must
change an old observation or a requested output colour. -/
theorem repair_required
    (not_constant : ¬ ∃ c : Color, ∀ i, S.rewiringInput old i = c)
    (not_proper : ¬ CyclicProper k (S.rewiringInput old)) :
    ¬ ∃ enlarged : SideColoring RS S.inner', S.restrict enlarged = old ∧
      ∀ i, enlarged.color (S.outPort i).1 =
        reverseShift k (S.rewiringInput old) i := by
  rw [S.reverse_reconstruction_iff old]
  exact not_or.mpr ⟨not_constant, not_proper⟩

end
end Mettapedia.GraphTheory.FourColor.TubeSlab.ZigzagSlab
