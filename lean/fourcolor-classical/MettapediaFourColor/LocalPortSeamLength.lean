import MettapediaFourColor.LocalPortSeamIncome

/-!
# Counting all the windows inside a long run
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s : Finset W} {h p q x y z u v a b c e f j : W}
  [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}


omit [Fintype W] [DecidableEq W] in
theorem window {l u : ℕ} (limit : u ≤ d)
    (marks : ∀ i, l ≤ i.val → i.val < u → r i ∈ s) :
    u - (l + 4) ≤ (span (Active s r)).card := by
  let f (j : ℕ) := ((l + j : ℕ) : Fin d) + 1 + 1
  have sub (j) (m : j ∈ Finset.range (u - (l + 4))) : f j ∈ span (Active s r) := by
    have := Finset.mem_range.mp m
    have a (k : ℕ) (p : l ≤ k) (q : k < u) : r (k : Fin d) ∈ s := by
      have v : (k : Fin d).val = k := Nat.mod_eq_of_lt (by omega)
      exact marks _ (by omega) (by omega)
    rw [mem_span]
    simp only [f,Active,add_sub_cancel_right]
    simp only [← Nat.cast_one (R := Fin d),← Nat.cast_add]
    exact ⟨⟨a _ (by omega) (by omega),a _ (by omega) (by omega),a _ (by omega) (by omega),
      a _ (by omega) (by omega)⟩,a _ (by omega) (by omega),a _ (by omega) (by omega),
      a _ (by omega) (by omega),a _ (by omega) (by omega)⟩
  have inj : Set.InjOn f ↑(Finset.range (u - (l + 4))) := by
    intro i hi j hj e
    have := Finset.mem_range.mp hi
    have := Finset.mem_range.mp hj
    have t : (((l + i : ℕ) : Fin d)).val = (((l + j : ℕ) : Fin d)).val :=
      congrArg Fin.val (add_right_cancel (add_right_cancel e))
    change (l + i) % d = (l + j) % d at t
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at t
    omega
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f sub inj

omit [Fintype W] [DecidableEq W] in
theorem all_windows (marks : ∀ i, r i ∈ s) :
    (span (Active s r)).card = d := by
  simp [span,Active,marks]

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
