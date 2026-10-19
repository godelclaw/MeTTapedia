import Mettapedia.GraphTheory.FourColor.L0WiredEvenEndRepair

/-! # Separate planar matchings do not supply a joint planar matching

One retained wire and one exterior strand are each noncrossing. Their
union crosses, even with disjoint endpoint domains and the alternating-end
word's exact active set. This refutes a representation shortcut, not P2
or the existence of a successful physical colouring.
-/

namespace Mettapedia.GraphTheory.FourColor.JointWireMatchingObstruction

open Compositional.CyclicBoundaryMatching
open scoped Matrix

def wire : Fin 5 → Fin 5 := ![0,4,2,3,1]
def exterior : Fin 5 → Fin 5 := ![3,1,2,0,4]
def joint : Fin 5 → Fin 5 := ![3,4,2,0,1]

theorem exact_union : ∀ p, joint p=if wire p=p then exterior p else wire p := by
  decide +kernel

theorem disjoint_domains : ∀ p, wire p≠p → exterior p=p := by decide +kernel

theorem involutions : Function.Involutive wire ∧ Function.Involutive exterior ∧
    Function.Involutive joint := by
  unfold Function.Involutive
  decide +kernel

theorem separate_noncrossing : IsNoncrossingMatching wire ∧ IsNoncrossingMatching exterior := by
  unfold IsNoncrossingMatching ChordsCross
  decide +kernel

theorem joint_crosses : ¬IsNoncrossingMatching joint := by
  unfold IsNoncrossingMatching ChordsCross
  decide +kernel

theorem retained_word :
    L0EvenEndRepair.initialWord 0 1=L0EvenEndRepair.initialWord 0 4 ∧
      ∀ p : Fin 5, joint p≠p ↔ p.val≠2 := by decide +kernel

theorem countermodel :
    (Function.Involutive wire ∧ Function.Involutive exterior ∧ Function.Involutive joint) ∧
    (∀ p, joint p=if wire p=p then exterior p else wire p) ∧
    (∀ p, wire p≠p → exterior p=p) ∧
    (IsNoncrossingMatching wire ∧ IsNoncrossingMatching exterior) ∧
    ¬IsNoncrossingMatching joint ∧
    (L0EvenEndRepair.initialWord 0 1=L0EvenEndRepair.initialWord 0 4 ∧
      ∀ p : Fin 5, joint p≠p ↔ p.val≠2) :=
  ⟨involutions,exact_union,disjoint_domains,separate_noncrossing,joint_crosses,retained_word⟩

end Mettapedia.GraphTheory.FourColor.JointWireMatchingObstruction
