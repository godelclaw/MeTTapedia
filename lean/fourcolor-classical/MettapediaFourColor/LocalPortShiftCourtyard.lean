import MettapediaFourColor.LocalPortShiftSleeve
import MettapediaFourColor.LocalPortExchangeRank
import MettapediaFourColor.LocalPortExchangeAvoid

/-!
# Two different exchange orders on the same seven-sided disk
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shift
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Sleeve

open Vertex Vertex.Exchange Vertex.Exchange.Turn

def secondSet (i : V) := i = 8 ∨ i = 9 ∨ i = 14
def lastSet (i : V) := i = 6 ∨ i = 7

instance (i) : Decidable (secondSet i) := by unfold secondSet; infer_instance
instance (i) : Decidable (lastSet i) := by unfold lastSet; infer_instance

abbrev a := tone 2
abbrev b := tone 1
abbrev trial := result start 1 8 16 a b secondSet lastSet
def other := field 0x27b7e12329c64bc7278789e7712
def h (i : V) := if i = 0 ∨ i = 3 then 1 else 0

private theorem each {P : V → V → Prop} [∀ i j, Decidable (P i j)]
    (t : links.all (fun s => decide (P s.1 s.2 ∧ P s.2 s.1)) = true) :
    ∀ ⦃i j⦄, graph.Adj i j → P i j := by
  intro i j e
  have two := List.all_eq_true.mp t
  rcases e with x|x
  · exact (of_decide_eq_true (two (i,j) x)).1
  exact (of_decide_eq_true (two (j,i) x)).2

theorem contact : Contact graph start 1 8 16 9 a b secondSet lastSet := by
  refine ⟨⟨by decide,by decide,by decide⟩,?_,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_,?_,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,?_⟩
  · rintro i j ⟨x,y,e⟩ k
    rcases gaps.1.2 e k with ⟨t,_⟩|⟨_,t⟩
    · exact x t
    · exact y t
  · exact ⟨.inl (by decide +kernel),.inl (by decide +kernel),.inr (by decide +kernel)⟩
  · unfold Exchange.Sealed Turn.segment
    apply each
    decide +kernel
  · apply each
    decide +kernel
  · unfold Turn.segment
    apply each
    decide +kernel
  · have guard : ∀ ⦃i j⦄, graph.Adj i j → i = 1 →
        j ≠ 16 ∧ (lastSet j → start j = a) ∧ (¬lastSet j → j = 8 ∨ start j ≠ a) := by
      apply each
      decide +kernel
    exact fun _ e => guard e rfl

theorem exact_revisit :
    Proper graph trial ∧ Plan (erase graph (· = 1)) start trial (· ≠ 8) ∧
    ¬Plan (erase graph (· = 1)) start trial (fun _ => True) :=
  contact.sharp

theorem alternative : Proper graph other ∧
    Plan (erase graph (· = 1)) start other (fun _ => True) := by
  have ok : Proper graph other := by
    unfold Proper
    apply each
    decide +kernel
  have ranks : ∀ ⦃i j⦄, graph.Adj i j → i ≠ 1 → j ≠ 1 → other i = start j →
      h j ≤ h i ∧ (h i = h j → other j = start i) := by
    apply each
    decide +kernel
  refine ⟨ok,(ranks_iff (G := erase graph (· = 1)) (q := other)
    (fun _ _ e => ok e.2.2)).mpr ⟨h,?_⟩⟩
  exact fun _ _ e => ranks e.2.2 e.1 e.2.1

end Sleeve

end
end FourColor.Augment.Local.Port.Dual.Moment.Shift
