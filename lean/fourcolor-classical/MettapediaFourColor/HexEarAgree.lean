import MettapediaFourColor.HexEarLogic

/-!
# Putting the replies and the exchanges on the same exteriors
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p : W → Ink} {w : Word 6}

variable {S : Set W} {B : N → Set W}

/-- A question about a word means that a full exterior witness exists. -/
def offers (H : SimpleGraph W) (z : Fin 6 → W) (n : ℕ) : Bool :=
  if RingCut.Visits H z (word n) then true else false

theorem read (n : ℕ) : offers H z n = true ↔ RingCut.Visits H z (word n) := by
  simp [offers]

variable [Finite W]

theorem CapModel.answers (b : CapModel H S B z) (small : Supply H)
    (conn : H.Connected) (disk : PlanarCuts (erase H (· ∉ S)) z) :
    Expected (offers (erase H (· ∉ S)) z) := by
  constructor
  · intro r m
    obtain ⟨n,k,t⟩ := b.reply small conn r (sound_requests r m)
    exact List.any_eq_true.mpr ⟨n,k,(read _).mpr t⟩
  intro r m
  rw [Bool.or_eq_true]
  by_cases a : offers (erase H (· ∉ S)) z r.1 = true
  · obtain ⟨n,k,t⟩ := answer disk r (sound_turns r m) ((read _).mp a)
    exact .inr (List.any_eq_true.mpr ⟨n,k,(read _).mpr t⟩)
  · exact .inl (by simpa using a)

omit [Finite W] in
theorem agree {H' : SimpleGraph W} {z' : Fin 6 → W}
    (a : Expected (offers H z)) (b : Expected (offers H' z')) :
    ∃ p q, Vertex.Proper H p ∧ Vertex.Proper H' q ∧ Clasp (p ∘ z) (q ∘ z') := by
  by_contra bad
  refine consistency _ _ ⟨a,b,?_⟩
  intro j m
  rw [Bool.or_eq_true]
  by_cases e : offers H z j.1 = true
  · right
    have r : offers H' z' j.2 ≠ true :=
      fun h => bad (clasp m ((read _).mp e) ((read _).mp h))
    simpa using r
  · exact .inl (by simpa using e)

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
