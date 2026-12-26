import MettapediaFourColor.LocalPortSixProfile

/-!
# Four compatible exit patterns from a single class

Choose two opposite edges of the six-cycle of spoke positions.
For every choice of one end on each edge there is a colouring
with a common change on the two ends and another common change
on all four other spokes. The four colourings can be different.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Six
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}

def left (k : Fin 3) (i : Fin 2) : Fin 6 :=
  (![5,1,0] : Fin 3 → Fin 6) k + (if i = 0 then 0 else 1)

def right (k : Fin 3) (i : Fin 2) : Fin 6 := left k i + 3

def cell (k : Fin 3) (i j : Fin 2) : Fin 20 :=
  ![![![1,0],![8,12]],![![6,5],![2,1]],![![12,13],![7,6]]] k i j

private theorem cells :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → Full w → ∀ k i j, signature w = signatures (cell k i j) →
      PairAt w (left k i) (right k j) := by
  unfold PairAt
  decide +kernel

theorem read_cell (ok : Proper w) (all : Full w) (k : Fin 3) (i j : Fin 2)
    (sig : signature w = signatures (cell k i j)) : PairAt w (left k i) (right k j) := by
  refine reduce (fun v => signature v = signatures (cell k i j) →
    PairAt v (left k i) (right k j)) ?_ ?_ ok all sig
  · intro x y v ih h
    apply (fixed_pair x y _ _).mp
    apply ih
    by_contra bad
    have r := fixed_entry (w := v) x y (cell k i j)
    simp [entry,h,bad] at r
  · exact fun x y z t a b => cells x y z t a b k i j

theorem dense (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z)) :
    ∃ k, ∀ i j, (S.card : ℤ) ≤ 30 * frequency S z (cell k i j) := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,_,_,_,sz,eq⟩ := distribution disk cl rim all
  have pick : a+b+c ≤ 3*a ∨ a+b+c ≤ 3*b ∨ a+b+c ≤ 3*c := by omega
  rcases pick with p | p | p
  · refine ⟨0,fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [eq,counts,cell] <;> omega
  · refine ⟨1,fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [eq,counts,cell] <;> omega
  · refine ⟨2,fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [eq,counts,cell] <;> omega

theorem rectangle (disk : Divides H z) (cl : Closed H S) (ne : S.Nonempty)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z)) :
    ∃ k, ∀ i j, ∃ p ∈ S, PairAt (p ∘ z) (left k i) (right k j) := by
  obtain ⟨k,h⟩ := dense disk cl rim all
  refine ⟨k,fun i j => ?_⟩
  have t := h i j
  have := Finset.card_pos.mpr ne
  obtain ⟨p,hp,c⟩ := witness (show 0 < frequency S z (cell k i j) by omega)
  exact ⟨p,hp,read_cell (rim p hp) (all p hp) k i j c⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Six
