import MettapediaFourColor.LocalPortTallyCounts

/-!
# Switching one component and keeping the other colours fixed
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


def trade (p : W → Ink) (a b : Ink) (C : Set W) (i : W) :=
  if i ∈ C then Equiv.swap a b (p i) else p i

variable {C : Set W}

theorem reset : trade (trade p a b C) a b C = p := by
  funext i; by_cases h : i ∈ C <;> simp [h,trade]

theorem trade_pair : sites x (trade p a b C) a b = sites x p a b := by
  funext i
  simp only [sites,trade]
  split
  · rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_eq_iff,Equiv.swap_apply_left,
      Equiv.swap_apply_right,or_comm]
  rfl

theorem untouched (l : c ≠ a) (r : c ≠ b) :
    tone x (trade p a b C) c = tone x p c := by
  funext i
  simp only [tone,trade]
  split
  · rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_of_ne_of_ne l r]
  rfl

theorem holds (l : c ≠ a) (r : c ≠ b) : trade p a b C i = c ↔ p i = c := by
  unfold trade
  split
  · rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_of_ne_of_ne l r]
  rfl

variable [Fintype W]

theorem preserves (G : SimpleGraph W) (l : c ≠ a) (r : c ≠ b) :
    weight G x (trade p a b C) c = weight G x p c := by
  unfold weight
  rw [untouched l r]

theorem changes (u : C ∈ pieces G (sites x p a b)) (ne : a ≠ b) :
    trade p a b C ≠ p := by
  intro e
  obtain ⟨i,hi,rfl⟩ := instance_of.mp u
  have t := congrFun e i
  rw [trade,ite_eq_left (self G hi)] at t
  rcases hi.2 with m|m
  · rw [m,Equiv.swap_apply_left] at t
    exact ne t.symm
  rw [m,Equiv.swap_apply_right] at t
  exact ne t

theorem trading (ok : Vertex.Proper (holeAt G x) p)
    (u : C ∈ pieces G (sites x p a b)) (ne : a ≠ b) :
    Vertex.Route (holeAt G x) p (trade p a b C) := by
  have one (i j : W) (ij : (holeAt G x).Adj i j) (hi : i ∈ C) (hj : j ∉ C) :
      Equiv.swap a b (p i) ≠ p j := by
    intro w
    have m := locate u hi
    have n : sites x p a b j := by
      refine ⟨ij.2.1,?_⟩
      rcases m.1.2 with h|h
      · rw [h,Equiv.swap_apply_left] at w
        exact .inr w.symm
      rw [h,Equiv.swap_apply_right] at w
      exact .inl w.symm
    exact hj ((m.2.symm.trans (same ij.2.2 m.1 n)).symm ▸ self G n)
  apply Cube.Phase.route (a := a+b) _ ok
  refine ⟨(show ∀ x y : Ink, x ≠ y → x+y ≠ 0 by decide) _ _ ne,?_,?_⟩
  · intro i j ij
    simp only [trade]
    split <;> split
    · exact (Equiv.swap a b).injective.ne (ok ij)
    · exact one _ _ ij ‹_› ‹_›
    · exact (one _ _ ij.symm ‹_› ‹_›).symm
    exact ok ij
  intro i
  unfold trade
  split
  · exact (show ∀ c a b : Ink, c = Equiv.swap a b c ∨ c+(a+b) = Equiv.swap a b c by
      decide +kernel) _ _ _
  exact .inl rfl

end
end FourColor.Augment.Local.Port.Vertex.Tally
