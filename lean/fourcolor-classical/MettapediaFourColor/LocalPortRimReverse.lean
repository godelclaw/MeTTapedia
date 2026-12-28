import MettapediaFourColor.LocalPortShores

/-!
# Reflecting a separating cut at any rim length
-/
namespace FourColor.Augment.Local.Port.Dual.RimStep
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k]
  {j : Fin k} {z : Fin k → W} {t : W} {P : Word k → Prop}

open Fin.NatCast

/-- Two binary tests changing at exactly the same gaps coincide
everywhere or differ everywhere. -/
theorem same_jumps {p q : Fin k → Prop}
    (jumps : ∀ i, (¬ (p i ↔ p (i+1))) ↔ (¬ (q i ↔ q (i+1)))) :
    (∀ i, p i ↔ q i) ∨ (∀ i, ¬p i ↔ q i) := by
  have move (n : ℕ) : (p (n : Fin k) ↔ q (n : Fin k)) ↔ (p 0 ↔ q 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← ih]
      have h := jumps (n : Fin k)
      tauto
  have fixed (i : Fin k) : (p i ↔ q i) ↔ (p 0 ↔ q 0) := by simpa using move i.val
  by_cases e : p 0 ↔ q 0
  · exact .inl (fun i => (fixed i).mpr e)
  right
  intro i
  have h := mt (fixed i).mp e
  tauto

theorem flip_side (c i j : Fin k) (ne : i ≠ j) :
    (∀ x, between (c-i-1) (c-j-1) (c-x) ↔ between i j x) ∨
    (∀ x, ¬between (c-i-1) (c-j-1) (c-x) ↔ between i j x) := by
  apply same_jumps
  intro x
  have apart : c-i-1 ≠ c-j-1 := by simpa using ne
  have h := between_step apart (c-x-1)
  rw [sub_add_cancel,iff_comm (a := between _ _ _)] at h
  rw [show c-(x+1) = c-x-1 by abel,h,between_step ne]
  simp

/-- Reversal interchanges the endpoints at every crossing. -/
theorem flip_cut (c : Fin k) (disk : Divides H z) : Divides H (fun x => z (c-x)) := by
  intro p a i turn
  have act : Turn (p ∘ z) a (c-i-1) := by
    simpa only [Turn,Function.comp_apply,sub_add_cancel,← sub_sub] using Ne.symm turn
  obtain ⟨j,ne,other,b,flat,on⟩ := disk p a (c-i-1) act
  let l := c-j-1
  have eq : c-l-1 = j := by unfold l; abel
  have diff : l ≠ i := fun e => ne (by rw [← e,eq])
  refine ⟨l,diff,?_,?_⟩
  · rw [← eq] at other
    simpa only [Turn,Function.comp_apply,sub_add_cancel,← sub_sub] using Ne.symm other
  rcases flip_side c i l diff.symm with keep|swap
  · refine ⟨b,flat,fun x => ?_⟩
    rw [on,← eq]
    exact keep x
  refine ⟨fun v => b v + 1,fun v w e h => congrArg (· + 1) (flat e h),fun x => ?_⟩
  rw [show ∀ x : F2, x+1 ≠ 0 ↔ ¬x ≠ 0 by decide +kernel,on,← eq]
  exact swap x

end
end FourColor.Augment.Local.Port.Dual.RimStep
