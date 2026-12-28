import MettapediaFourColor.StraightPoleAnchorFour

/-!
# A four-run and the load at a decagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

theorem decagon_load (f b : Index 5 → Prop) [DecidablePred f] [DecidablePred b]
    (beg : ∀ i, i ∈ ({0,1,2,3} : Finset (Index 5)) → f i)
    (mid : ∀ i, f i → f (i+2) → f (i+1)) (clear : ClearsFive f b)
    (absent : ∀ i : Index 5, (∀ j : Index 5, runTen.width j = 1 → f (i-j)) → False)
    (w : ℕ) (bound : 2*w ≤ (Finset.univ.filter f).card +
      (Finset.univ.filter (trim f)).card) :
    6*w + 2*(Finset.univ.filter b).card ≤ 24 := by
  let v (i) := decide (f i)
  have read (i) : v i = true ↔ f i := decide_eq_true_iff
  have eq : ![true,true,true,true,v 4,v 5,v 6,v 7,v 8,v 9] = (v : Index 5 → Bool) := by
    funext i
    fin_cases i <;> first | rfl | exact ((read _).mpr (beg _ (by decide))).symm
  have test := decagon_words (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
  dsimp only at test
  rw [eq] at test
  simp only [read,ne_eq] at test
  have cap := packed_trim f b clear
  rcases test mid with ⟨i,hi⟩ | ⟨lim,short⟩
  · exact (absent i hi).elim
  have count : (Finset.univ.filter fun i => f i ∧ ¬f (i+2)).card =
      (Finset.univ.filter (trim f)).card := by
    congr 1
    ext i
    simp [trim]
  rw [count] at lim
  have tight : (Finset.univ.filter f).card + (Finset.univ.filter (trim f)).card ≤ 9 := by
    exact lim
  simp only [count] at short
  by_cases pos : 0 < (Finset.univ.filter b).card
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    obtain ⟨a,c,d,e,g,_⟩ := clear i (Finset.mem_filter.mp hi).2
    have low : (Finset.univ.filter f).card + (Finset.univ.filter (trim f)).card ≤ 7 :=
      short i a c d e g
    omega
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
