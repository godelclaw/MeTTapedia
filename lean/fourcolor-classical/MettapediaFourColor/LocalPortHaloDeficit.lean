import MettapediaFourColor.LocalPortHaloTally

/-!
# An unbounded gap between independent sets and colour classes

For every colour, each block costs at least one vertex against
the maximum independent set. The construction of the colouring
itself remains the same for every positive number of blocks.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

open Place
variable {k : ℕ}

variable [Fintype I] {w : Node k I → Ink}

def onInk (w : Node k I → Ink) (d : Ink) (v : Node k I) : ℕ := if w v = d then 1 else 0

omit [Fintype I] in
theorem legal (ok : Vertex.Proper (chain s k) w) (d : Ink) : choice s k (onInk w d) := by
  refine ⟨fun i => ?_,?_⟩
  · unfold onInk
    split <;> decide
  intro i j e
  have u := ok e
  unfold onInk
  split_ifs with a b <;> first | exact (u (a.trans b.symm)).elim | decide

omit [Fintype I] in
theorem attainable (s : Equiv.Perm I) (k : ℕ) : choice s k takeSet := by
  refine ⟨fun i => ?_,fun _ _ e => takes e⟩
  unfold takeSet marked
  cases (project i).2 <;> simp [center]

theorem loss (ok : Vertex.Proper (chain s k) w) (move : ∀ i, s i ≠ i)
    {n : ℕ} (lap : (s ^ n) i = i) (gap : n % 3 ≠ 0) (d : Ink) (j : Fin (k + 1)) :
    mass (onInk w d) j + 1 ≤ 4 * Fintype.card I := by
  let f := onInk w d
  have pick (b) := (legal ok d).read move j b
  have z (b) : cut f j b pole = 0 := by simp [cut]
  have hi := (pick false).open_bound (z false)
  have lo := (pick true).open_bound (z true)
  by_contra! h
  unfold mass at h
  have no (b : Bool) (a : I) : w (site j b (u a)) ≠ d := by
    have top : 2 * Fintype.card I ≤ score false (cut (onInk w d) j b) := by
      cases b <;> omega
    have u := (pick b).open_off (z b) top a
    intro eq
    simp [cut,onInk,eq] at u
  obtain ⟨a,e|e⟩ := (sub_belt ok move j).all lap gap d
  · exact no false a e
  exact no true a e

theorem deficit (ok : Vertex.Proper (chain s k) w) (move : ∀ i, s i ≠ i)
    {n : ℕ} (lap : (s ^ n) i = i) (gap : n % 3 ≠ 0) (d : Ink) :
    (∑ v, onInk w d v) + (k + 1) ≤ ∑ v : Node k I, takeSet v := by
  have b : (∑ j, (mass (onInk w d) j + 1)) ≤ ∑ _ : Fin (k + 1), 4 * Fintype.card I :=
    Finset.sum_le_sum (fun j _ => loss ok move lap gap d j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] at b
  rw [tally,mark_count,add_assoc]
  exact Nat.add_le_add (Nat.add_le_add ((legal ok d).1 _) ((legal ok d).1 _)) b

theorem gap_chain (n k : ℕ) (gap : (n + 5) % 3 ≠ 0) :
    let s := FiniteAntiprism.cycle n
    Islands.Sides.paintable (chain s k) ∧
    choice s k takeSet ∧
    (∀ f, choice s k f → ∑ v, f v ≤ 2 + (k + 1) * (4 * (n + 5))) ∧
    ∀ w, Vertex.Proper (chain s k) w → ∀ d,
      (Finset.univ.filter fun v => w v = d).card + (k + 1) ≤ 2 + (k + 1) * (4 * (n + 5)) := by
  refine ⟨chain_colour n k,attainable _ _,fun f a => ?_,fun w ok d => ?_⟩
  · simpa only [mark_count,Fintype.card_fin] using a.maximum (FiniteAntiprism.no_fixed n)
  have v := deficit ok (FiniteAntiprism.no_fixed n) (full_lap n) gap d
  rw [mark_count] at v
  simpa [onInk] using v
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
