import MettapediaFourColor.LocalPortPersistRepair

/-!
# Packing two exterior transitions into each fixed-spoke block
-/
namespace FourColor.Augment.Local.Port.Dual.Persist
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {d m : Ink} {x y : W} {N : Finset W}

variable {k j : ℕ}

theorem split_walk (w : Walk G x N p (j + k) q) :
    ∃ t, Walk G x N p j t ∧ Walk G x N t k q := by
  induction k generalizing q with
  | zero => exact ⟨q,w,.start (target w).1 (target w).2⟩
  | succ k ih =>
    rw [← Nat.add_assoc] at w
    cases w with
    | next h r s =>
      obtain ⟨t,a,b⟩ := ih h
      exact ⟨t,a,.next b r s⟩

theorem pack [Finite W] (ring : Ring G x N) (five : N.card = 5)
    (w : Walk G x N p (2 * k) q) : Blocks G x N p k q := by
  induction k generalizing q with
  | zero =>
    rw [Nat.mul_zero] at w
    cases w
    exact .start
  | succ k ih =>
    rw [Nat.mul_succ] at w
    obtain ⟨t,a,b⟩ := split_walk w
    obtain ⟨y,l,r,h⟩ := hold ring five b (by decide)
    exact .add (ih a) ((ring y).mp (Finset.mem_filter.mp l).1) l r
      (at_spoke ring (source b).1 (Finset.mem_filter.mp l).2)
      (at_spoke ring (target b).1 (Finset.mem_filter.mp r).2) h

/-- With k saturated transitions and one last round, use (k−1)/2
changes of mark, rounded down with truncated subtraction. -/
theorem schedule [Finite W] (ring : Ring G x N) (five : N.card = 5)
    (w : Walk G x N p k q) (last : Round (Hole G x) q r d)
    (miss : ∀ i ∈ N, r i ≠ m) :
    Vertex.Proper G (put x r m) ∧
    ∃ t, Blocks G x N p ((k-1)/2) t ∧
      ∃ y ∈ choices N t, G.Adj x y ∧
        Vertex.Proper (Spoke G x y) (put x t (t y)) ∧
        Vertex.Route (Spoke G x y) (put x t (t y)) (put x r m) := by
  let a := (k-1)/2
  have rest : k - 2*a ≤ 2 := by dsimp [a]; omega
  have full : Walk G x N p (2*a+(k-2*a)) q := by
    rwa [show 2*a+(k-2*a) = k by dsimp [a]; omega]
  obtain ⟨t,l,h⟩ := split_walk full
  obtain ⟨ok,T,sz,sub,all⟩ := repair ring five h last miss
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  exact ⟨ok,t,pack ring five l,y,sub hy,(ring y).mp (Finset.mem_filter.mp (sub hy)).1,all y hy⟩

end
end FourColor.Augment.Local.Port.Dual.Persist
