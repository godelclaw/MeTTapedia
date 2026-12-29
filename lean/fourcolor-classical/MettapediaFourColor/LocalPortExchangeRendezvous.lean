import MettapediaFourColor.LocalPortExchangePrepare
import MettapediaFourColor.LocalPortExchangeObstruction

/-!
# Two preparations followed by the same joint repair in both orientations
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment
namespace Closure.Hinge
open Twin

def blue (i : V) := i ∈ [4,5,8,9,12,15,16,18,19,24,26,27]
def red (i : V) := i = 5 ∨ i = 10
def west (i : V) := i = 0 ∨ i = 2 ∨ i = 6
def east (i : V) := i ∈ [3,5,11,14,20,21,22,23]

instance (i) : Decidable (blue i) := by unfold blue; infer_instance
instance (i) : Decidable (red i) := by unfold red; infer_instance
instance (i) : Decidable (west i) := by unfold west; infer_instance
instance (i) : Decidable (east i) := by unfold east; infer_instance

abbrev b := tone 1
abbrev a := tone 2
def update (p : V → Ink) (S : V → Prop) [DecidablePred S] (c : Ink) (i : V) :=
  if S i then p i + c else p i

private theorem update_eq (p : V → Ink) (S : V → Prop) [DecidablePred S] (c : Ink) :
    update p S c = change p S c := by
  ext1 i
  by_cases u : S i
  · rw [update,ite_eq_left u,changed u]
  rw [update,ite_eq_right u,untouched u]

def phase := update start blue b
def middle := update phase red (tone 3)
def finalField := update (update middle west a) east b

private theorem each {P : V → V → Prop} [∀ i j, Decidable (P i j)]
    (t : links.all (fun s => decide (P s.1 s.2 ∧ P s.2 s.1)) = true) :
    ∀ ⦃i j⦄, graph.Adj i j → P i j := by
  intro i j e
  have two := List.all_eq_true.mp t
  rcases e with x|x
  · exact (of_decide_eq_true (two (i,j) x)).1
  exact (of_decide_eq_true (two (j,i) x)).2

theorem first : Prepare graph 0 3 start phase := by
  refine ⟨blue,b,by decide,by decide,?_,update_eq _ _ _⟩
  unfold Sealed
  apply each
  decide +kernel

theorem second : Prepare graph 0 3 phase middle := by
  refine ⟨red,tone 3,by decide,by decide,?_,update_eq _ _ _⟩
  unfold Sealed
  apply each
  decide +kernel

theorem pair : Twin.Pair graph middle 0 3 a b west east := by
  refine ⟨second.keep (first.keep ready),⟨by decide,by decide,by decide⟩,
    by decide,by decide,by decide +kernel,?_,?_⟩
  · have chk : ∀ ⦃i j⦄, graph.Adj i j → i ≠ 3 → j ≠ 3 → west i → ¬west j →
        middle i + middle j ≠ a := by
      apply each
      decide +kernel
    exact fun _ _ e => chk e.2.2 e.1 e.2.1
  have chk : ∀ ⦃i j⦄, graph.Adj i j → i ≠ 0 → j ≠ 0 → east i → ¬east j →
      middle i + middle j ≠ b := by
    apply each
    decide +kernel
  exact fun _ _ e => chk e.2.2 e.1 e.2.1

theorem clearSide : Twin.Clear graph middle a b west east := by
  unfold Twin.Clear
  apply each
  decide +kernel

/-- The preparations leave the defective edge intact. Both openings
can then reach the same complete field. Only vertex 5 can be used
in more than one of the three stages. -/
theorem one_revisit : Proper graph finalField ∧
    ∀ m : V, m = 0 ∨ m = 3 → Plan (erase graph (· = m)) start finalField (· ≠ 5) := by
  have join : Twin.paint middle a b west east = finalField := by
    rw [finalField,update_eq,update_eq]
    rfl
  have check := pair.both clearSide
  rw [join] at check
  obtain ⟨ok,w,e⟩ := check
  refine ⟨ok,fun m side => ?_⟩
  have part : Plan (erase graph (· = m)) start middle (· ≠ 5) :=
    (first.plan ready side).join (second.plan (first.keep ready) side)
      (fun _ _ => ⟨trivial,trivial⟩) (by decide +kernel)
  have last : Plan (erase graph (· = m)) middle finalField (fun _ => True) := by
    rcases side with rfl|rfl
    · exact w
    exact e
  exact part.join last (fun _ k => ⟨k,trivial⟩) (by decide +kernel)

theorem sharp (m : V) (side : m = 0 ∨ m = 3) :
    (∃ q, Proper graph q ∧ Plan (erase graph (· = m)) start q (· ≠ 5)) ∧
    ¬∃ q, Proper graph q ∧ Plan (erase graph (· = m)) start q (fun _ => True) :=
  ⟨⟨_,one_revisit.1,one_revisit.2 m side⟩,
    fun ⟨_,ok,plan⟩ => obstructed side ok plan⟩

end Closure.Hinge

end
end FourColor.Augment.Local.Port.Vertex.Exchange
