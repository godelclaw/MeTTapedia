import MettapediaFourColor.LocalPortPipeArms

/-!
# A direct exit on two straight tracks

Use red for the wires. Alternate blue and purple around each polygon.
A single switch goes up column one, crosses at the cap and comes down
column zero. No choice is made independently at a seam.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

instance (x y z : Ink) : Decidable (Fork x y z) :=
  decidable_of_iff (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + (y + z) = 0)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.live,h.back,h.next,h.sum⟩⟩

def paint {k : ℕ} (i : Fin k) := if i.val % 2 = 0 then blue else purple

def roof (t i : Column) := if i.val % 2 = t.val % 2 then purple else blue

def start (n : ℕ) (t : Column) : Field n where
  pent := paint
  link := fun _ => red
  turn := paint
  wire := fun _ _ => red
  right := fun _ _ => blue
  left := fun _ _ => purple
  top := roof t

def straight (n : ℕ) : Field n where
  pent := fun i => if i = 0 then red else paint i
  link := fun i => if i = 0 then blue else red
  turn := fun i => if i = 0 ∨ i = 2 then red else paint i
  wire := fun _ i => if i = 0 ∨ i = 1 then blue else red
  right := fun _ i => if i = 0 ∨ i = 1 then red else blue
  left := fun _ _ => purple
  top := fun i => if i = 0 then red else roof 1 i

theorem start_legal (n : ℕ) (t : Column) : Legal (start n t) := by
  refine ⟨?_,?_,?_,fun _ => ?_,fun _ => ?_,?_⟩ <;> simp only [start] <;> revert t <;>
    decide +kernel

theorem straight_legal (n : ℕ) : Legal (straight n) := by
  refine ⟨?_,?_,?_,fun _ => ?_,fun _ => ?_,?_⟩ <;> simp only [straight] <;> decide +kernel

theorem start_solid (n : ℕ) (t : Column) : Solid (start n t) red := fun _ _ => rfl

theorem straight_pair (n : ℕ) : Pair purple (start n 1) (straight n) := by
  rintro (i|i|i|⟨j,i⟩|⟨j,i⟩|⟨j,i⟩|i) <;>
    simp only [Rows.get,Sum.elim_inl,Sum.elim_inr,Function.uncurry_apply_pair,
      straight,start] <;> revert i <;> decide +kernel

theorem straight_cost (n : ℕ) : cost (start n 1) (straight n) = 4 * (n + 1) + 3 := by
  rw [cost]
  have p : dist (start n 1).pent (straight n).pent = 1 := by
    simp only [start,straight]; decide +kernel
  have b : dist (start n 1).link (straight n).link = 1 := by
    simp only [start,straight]; decide +kernel
  have t : dist (start n 1).turn (straight n).turn = 2 := by
    simp only [start,straight]; decide +kernel
  have w (j) : dist ((start n 1).wire j) ((straight n).wire j) = 2 := by
    simp only [start,straight]; decide +kernel
  have r (j) : dist ((start n 1).right j) ((straight n).right j) +
      dist ((start n 1).left j) ((straight n).left j) = 2 := by
    simp only [start,straight]; decide +kernel
  have q : dist (start n 1).top (straight n).top = 1 := by
    simp only [start,straight]; decide +kernel
  simp only [p,b,t,w,r,q,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem straight_exit (n : ℕ) : Atom purple (start n 1) (straight n) ∧ Exit (straight n) := by
  refine ⟨atom_direct (start_legal n _) (straight_legal n) (start_solid n _)
    (by decide) (straight_pair n) (straight_cost n) (by simp only [start,straight]; decide) rfl,?_⟩
  apply (straight_legal n).exit
  simp only [straight]
  decide

end
end FourColor.Augment.Local.Port.Pipe
