import MettapediaFourColor.LocalPortPipeStraight

/-!
# A diagonal circuit with exact cost four per join

The track starts at the consecutive outlets 4 and 5. Both column
numbers decrease by one on every 12-cycle. At the cap a single
choice of phase connects them by a purple edge.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

def track : ℕ → Column
  | 0 => 4
  | j + 1 => track j - 1

theorem track_succ (j : ℕ) : track (j+1) = track j - 1 := rfl

def cable (k i : Column) := if i = k ∨ i = k+1 then purple else red
def back (k i : Column) := if i = k ∨ i = k+1 then red else purple
def capEdge (k i : Column) := if i = k then red else roof k i

def slant (n : ℕ) : Field n where
  pent := paint
  link := fun _ => red
  turn := fun i => if i = 9 then red else paint i
  wire := fun j => cable (track j.val)
  right := fun _ _ => blue
  left := fun j => back (track j.val - 1)
  top := capEdge (track n)

theorem slant_legal (n : ℕ) : Legal (slant n) := by
  have t : ∀ k i : Column, Fork (cable k i) (back (k-1) (i-1)) blue := by decide +kernel
  have u : ∀ k i : Column, Fork (cable k i) blue (back k i) := by decide +kernel
  have v : ∀ k i : Column, Fork (cable k i) (capEdge k (i-1)) (capEdge k i) := by decide +kernel
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp only [slant, Fin.val_zero, Fin.val_castSucc,
    Fin.val_succ,Fin.val_last,track_succ]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _ => t _
  · exact fun _ => u _
  · exact v _

theorem slant_pair (n : ℕ) : Pair blue (start n (track n)) (slant n) := by
  have w : ∀ k i, cable k i = red ∨ cable k i = exchangeInk blue red := by decide +kernel
  have l : ∀ k i, back k i = purple ∨ back k i = exchangeInk blue purple := by decide +kernel
  have c : ∀ k i, capEdge k i = roof k i ∨ capEdge k i = exchangeInk blue (roof k i) :=
    by decide +kernel
  rintro (i|i|i|⟨j,i⟩|⟨j,i⟩|⟨j,i⟩|i) <;>
    simp only [Rows.get,Sum.elim_inl,Sum.elim_inr,Function.uncurry_apply_pair,slant,start]
  · exact .inl trivial
  · exact .inl trivial
  · revert i; decide +kernel
  · exact w _ _
  · exact .inl trivial
  · exact l _ _
  · exact c _ _

theorem slant_cost (n : ℕ) : cost (start n (track n)) (slant n) = 4 * (n + 1) := by
  have z {I : Type} [Fintype I] (v : I → Ink) : dist v v = 0 := by simp [dist,bit]
  have x : dist (start n (track n)).turn (slant n).turn = 1 := by
    simp only [start,slant]; decide +kernel
  have w : ∀ k, dist (fun _ => red) (cable k) = 2 := by decide +kernel
  have r : ∀ k, dist (fun _ => purple) (back k) = 2 := by decide +kernel
  have q : ∀ k, dist (roof k) (capEdge k) = 1 := by decide +kernel
  simp only [cost,x]
  simp only [start,slant,z,w,r,q,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]
  omega

theorem slant_atom (n : ℕ) : Atom blue (start n (track n)) (slant n) := by
  apply atom_cross (start_legal n _) (slant_legal n) (start_solid n _)
    (by decide) (slant_pair n) (slant_cost n)
  simp only [start,slant,Fin.val_zero]
  decide

end
end FourColor.Augment.Local.Port.Pipe
