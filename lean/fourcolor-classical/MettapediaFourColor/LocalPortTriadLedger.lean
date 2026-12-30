import MettapediaFourColor.LocalPortTriadWedge

/-!
# The square total of the five shifts at one centre
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
namespace Gram
variable {W : Type} {G : SimpleGraph W} {x y u v l : W} {z : Fin 5 → W}
  {p : W → Ink} {P Q : Fin 5 → W → Ink} {t : Fin 5}
variable {a b : W → Trit} {r : Fin 5 → W}

theorem adjacent_zero (d : Blink.Disk G x z) (m : Input G x z t p)
    (e : G.Adj u v) (f : G.Adj v l) (g : G.Adj l u) :
    orientation (extend x p) u v l = 0 ↔ hit x u v l ∧ hit (z (t+1)) u v l := by
  have cs := m.sums d.toRing d.cycle
  have ne := (d.center (t+1)).ne
  by_cases a : hit x u v l
  · rw [iff_true_intro a,true_and]
    rcases a with rfl|rfl|rfl
    · simpa [hit,ne] using first_wedge d m e f g
    · rw [roll,← slide cs e f g]
      simpa [hit,ne] using first_wedge d m f g e
    · rw [roll,roll _ v,slide cs g e f]
      simpa [hit,ne] using first_wedge d m g e f
  rw [iff_false_intro a,false_and,iff_false]
  unfold hit at a
  push Not at a
  obtain ⟨i,j,k⟩ := a
  simp only [orientation,extend,ite_eq_right i,ite_eq_right j,ite_eq_right k]
  exact nonzero m.outer ⟨i,j,e⟩ ⟨j,k,f⟩ ⟨k,i,g⟩

theorem ledger_turn (d : Blink.Disk G x z) (m : ∀ i, Input G x z i (P i))
    (e : G.Adj u v) (f : G.Adj v l) (g : G.Adj l u) : ledger x P v l u = ledger x P u v l :=
  Finset.sum_congr rfl fun i _ => congrArg (· ^ 2)
    (slide ((m i).sums d.toRing d.cycle) e f g)

theorem ledger_value (d : Blink.Disk G x z) (m : ∀ i, Input G x z i (P i))
    (e : G.Adj u v) (f : G.Adj v l) (g : G.Adj l u) :
    ledger x P u v l = if hit x u v l then 0 else 2 := by
  split
  next h =>
    rcases h with rfl|rfl|rfl
    · exact first_ledger d m e f g
    · rw [← ledger_turn d m e f g]
      exact first_ledger d m f g e
    · rw [ledger_turn d m g e f]
      exact first_ledger d m g e f
  next h =>
    have c : ∀ i, (orientation (extend x (P i)) u v l)^2 = 1 :=
      fun i => squared _ fun k => h ((adjacent_zero d (m i) e f g).mp k).1
    unfold ledger
    simp only [c, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    decide +kernel

end Gram

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
