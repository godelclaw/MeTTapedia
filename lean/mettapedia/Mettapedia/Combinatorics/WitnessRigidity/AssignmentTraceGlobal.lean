import Mettapedia.Combinatorics.WitnessRigidity.AssignmentTraceCoordinates
import Mettapedia.Combinatorics.WitnessRigidity.BinaryRealizationEnvelope

/-!
# Simultaneous equality without ones forces a coordinate space
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open LaminarMinors MonomialChart ReachableRows BinaryRealization

variable [Field K] [Fintype J] {V : Submodule K (J → K)} {B : Table a J K} {k : Fin a → J}

theorem extend (room : a < r) (width : r ≤ Fintype.card J)
    (inj : Function.Injective k) {l : J} (hl : l ∉ Set.range k) :
    ∃ (j : Fin r → J) (c : Fin a → Fin r) (t : Fin r),
      Function.Injective j ∧ Function.Injective c ∧ k = j ∘ c ∧ j t = l ∧ t ∉ univ.image c := by
  obtain ⟨j,f,hj,hf,e⟩ := extend_list room width (Fin.cons_injective_iff.mpr ⟨hl,inj⟩)
  refine ⟨j,f ∘ Fin.succ,f 0,hj,hf.comp (Fin.succ_injective _),?_,?_,?_⟩
  · funext i
    simpa using congrFun e i.succ
  · simpa using (congrFun e 0).symm
  intro mem
  obtain ⟨i,_,hi⟩ := mem_image.mp mem
  exact i.succ_ne_zero (hf hi)

omit [Fintype J] in
theorem columns (room : a ≤ r) (span : Submodule.span K (Set.range fun i => B i) = V)
    (hk : minors B k ≠ 0) {j : Fin r → J} {c : Fin a → Fin r}
    (hc : Function.Injective c) (eq : k = j ∘ c) :
    IndependentOn V j (univ.image c) := by
  obtain ⟨s,_,card⟩ := exists_subset_card_eq
    (show a ≤ (univ : Finset (Fin r)).card by simpa)
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans card)
  let w := fun i : s => B (e i)
  have sp : V = Submodule.span K (Set.range fun i : s => pad w i.val) := by
    rw [pad_span,show w = (fun i => B i) ∘ e from rfl,e.surjective.range_comp,span]
  rw [independent_iff sp,free_iff e B (pad_row w) hc,← eq]
  exact hk

variable [Fintype σ] {U : σ → Set (Fin r × J)}

theorem small (lam : Laminar U) (big : Large (board K U)) (pos : 0 < r)
    (root : 1 ∉ constants (board K U)) :
    WideMinors.count (board K U) < r := by
  rw [← lam.transfer K] at big root ⊢
  have h := lam.forest.chart K
  rw [WideMinors.count,chart_constants h]
  rw [chart_constants h] at root
  have ha := (chart_large h).mp big
  obtain ⟨s,T,f,sat⟩ := ha.close
  change WideMinors.count (linear K U) < r
  rw [sat.count ha f]
  by_contra! no
  have eq := eq_of_subset_of_card_le (subset_univ s) (by simpa)
  have one := KernelDerivative.root.resolve_right root
  have zero := detect ha f one (fun i hi => (hi (eq.symm ▸ mem_univ i)).elim)
  exact one_ne_zero (show (1 : K) = 0 from congrFun zero ⟨0,pos⟩)

theorem global (lam : Laminar U) (rect : Rectangles U) (big : Large (board K U))
    (root : 1 ∉ constants (board K U)) (room : WideMinors.count (board K U) < r)
    (all : ∀ j, Function.Injective j → ExactAt (board K U) j) :
    Coordinate (constants (board K U)) := by
  obtain ⟨j,hj⟩ := big
  have width : r ≤ Fintype.card J := by simpa using Fintype.card_le_of_injective j (distinct hj)
  obtain ⟨D,span,k,hk⟩ := choose (constants (board K U)) rfl
  apply coordinate rfl (distinct hk)
  intro l hl
  obtain ⟨p,c,t,hp,hc,eq,rfl,out⟩ := extend room width (distinct hk) hl
  exact rigid lam rect ⟨j,hj⟩ root hp (all p hp)
    (by rw [card_image_of_injective _ hc,card_univ,Fintype.card_fin])
    (columns room.le span hk hc eq) out

end Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
