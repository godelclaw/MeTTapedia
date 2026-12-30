import MettapediaFourColor.LocalPortTallyNames

/-!
# Every full rim has a unique starting position
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}


def start (z : Fin 5 → W) (i : Fin 5) := fun j => z (i+j)

theorem Ring.start (r : Ring G x z) (i : Fin 5) : Ring G x (start z i) where
  center j := r.center _
  rim j := by
    unfold Tally.start
    rw [← add_assoc]
    exact r.rim _
  full j e := by
    obtain ⟨k,h⟩ := r.full j e
    exact ⟨k-i,by simp [Tally.start,h]⟩

theorem Locked.start (l : Locked G x z S) (i : Fin 5) : Locked G x (start z i) S where
  ring := l.ring.start i
  closed := l.closed
  full p hp a := by
    obtain ⟨k,h⟩ := l.full p hp a
    exact ⟨k-i,by simp [Tally.start,h]⟩

theorem duplicate (l : Locked G x z S) (hp : p ∈ S) :
    ∃ i : Fin 5, p (z i) = p (z (i + 2)) := by
  have adj (i) : p (z i) ≠ p (z (i+1)) :=
    l.closed.good _ hp ⟨(l.ring.center _).ne.symm,(l.ring.center _).ne.symm,l.ring.rim i⟩
  have bad : ¬ Function.Injective (p ∘ z) := fun h =>
    (show ¬ Fintype.card (Fin 5) ≤ Fintype.card Ink by decide) (Fintype.card_le_of_injective _ h)
  rw [Function.Injective] at bad
  push Not at bad
  obtain ⟨i,j,h,ne⟩ := bad
  rcases (show ∀ i j : Fin 5, i ≠ j → j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2 by
    decide) i j ne with rfl|rfl|rfl|rfl
  · exact (adj _ h).elim
  · exact (adj _ h.symm).elim
  · exact ⟨_,h⟩
  exact ⟨_,h.symm⟩

theorem describe (l : Locked G x z S) (hp : p ∈ S) (same : p (z 0) = p (z 2)) :
    Readout p z (p (z 0)) (p (z 1)) (p (z 3)) (p (z 4)) := by
  suffices n : Names (p (z 0)) (p (z 1)) (p (z 3)) (p (z 4)) from
    ⟨n,rfl,rfl,same.symm,rfl,rfl⟩
  have k : ∀ a b c d : Ink, (∀ t, t = a ∨ t = b ∨ t = c ∨ t = d) →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := k (p (z 0)) (p (z 1)) (p (z 3)) (p (z 4)) (fun t => by
    obtain ⟨i,rfl⟩ := l.full p hp t
    fin_cases i
    exacts [.inl rfl,.inr (.inl rfl),.inl same.symm,.inr (.inr (.inl rfl)),.inr (.inr (.inr rfl))])
  exact ⟨a,b,c,d,e,f⟩

theorem unique (m : Readout p z a b c d) {i : Fin 5}
    (h : p (z i) = p (z (i + 2))) : i = 0 := by
  have t := (readout.mp m).2
  change (p ∘ z) i = (p ∘ z) (i + 2) at h
  rw [t] at h
  fin_cases i
  · rfl
  · exact (m.bc h).elim
  · exact (m.ad h).elim
  · exact (m.ac h.symm).elim
  · exact (m.bd h.symm).elim

theorem agree {i : Fin 5} (m : Readout p (start z i) a b c d) {j : Fin 5}
    (h : p (z j) = p (z (j + 2))) : i = j := by
  have u : j-i = 0 := unique m (i := j-i) (by simp [start,← add_assoc,h])
  exact (sub_eq_zero.mp u).symm

end
end FourColor.Augment.Local.Port.Vertex.Tally
