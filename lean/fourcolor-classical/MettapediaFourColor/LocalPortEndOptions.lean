import MettapediaFourColor.LocalPortEndRun
import MettapediaFourColor.LocalPortOppositeGain

/-!
# Pinning colours at the large vertices

The remaining vertices have degree at most three. A neighbour
of the pinned set loses one colour, even when it touches several
pins of the same colour. Keep a single choice for each pin.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H : V → Prop} {x y z a b c : V} {t : V → Fin 3}

def low (H : V → Prop) : Finset V := Finset.univ.filter fun v => ¬H v

omit [DecidableEq V] in
theorem mem_low : x ∈ low H ↔ ¬H x := by simp [low]

def Next (G : SimpleGraph V) (H : V → Prop) (x : V) := ∃ y, H y ∧ G.Adj x y

def options (G : SimpleGraph V) (H : V → Prop) (t : V → Fin 3) (x : V) : Finset Ink :=
  (Finset.univ.filter fun k => Next G H x → k ≠ t x).image palette

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem option_iff {k : Fin 3} :
    palette k ∈ options G H t x ↔ (Next G H x → k ≠ t x) := by
  constructor
  · intro h
    obtain ⟨i,m,e⟩ := Finset.mem_image.mp h
    rw [← distinct i k e]
    exact (Finset.mem_filter.mp m).2
  exact fun h => Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem option_size (G : SimpleGraph V) (H : V → Prop) (t : V → Fin 3) (x : V) :
    (options G H t x).card = if Next G H x then 2 else 3 := by
  unfold options
  rw [Finset.card_image_of_injective _ (fun i j => distinct i j)]
  by_cases h : Next G H x
  · have eq : Finset.univ.filter (fun k => Next G H x → k ≠ t x) =
        Finset.univ.erase (t x) := by ext; simp [h]
    rw [eq,Finset.card_erase_of_mem (Finset.mem_univ _),ite_eq_left h]
    decide
  simp [h]

def Small (G : SimpleGraph V) [G.LocallyFinite] (H : V → Prop) :=
  ∀ v, ¬H v → G.degree v ≤ 3

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem room (s : Small G H) (t : V → Fin 3) : Enough G (low H) (options G H t) := by
  classical
  intro i hi
  rw [option_size]
  have sub : Ring.near G (low H) i ⊆ G.neighborFinset i :=
    fun _ m => (mem_neighborFinset _ _ _).mpr (mem_near.mp m).2
  have bound : (G.neighborFinset i).card ≤ 3 := by
    rw [card_neighborFinset_eq_degree]
    exact s _ (mem_low.mp hi)
  split
  · obtain ⟨j,h,e⟩ := ‹Next G H i›
    have d := Finset.card_lt_card (show Ring.near G (low H) i ⊂ G.neighborFinset i from
      ⟨sub,fun r => mem_low.mp (mem_near.mp (r ((mem_neighborFinset _ _ _).mpr e))).1 h⟩)
    omega
  exact (Finset.card_le_card sub).trans bound

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
