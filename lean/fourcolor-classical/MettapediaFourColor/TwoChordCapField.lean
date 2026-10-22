import MettapediaFourColor.TwoChordBoundaryLock
import MettapediaFourColor.OrderedGreedyColouring

/-!
# One joint cap field with binary free ports

The ten-vertex core folds onto a seven-vertex graph with two earlier
neighbours in its order. A greedy three-colouring, the common rigid colour
zero and a fourth-colour choice
at each free port give one complete cap field. Its eight free observations
use only colours two and three and agree under reversal. These values will be transported jointly
through the annulus; no prescribed-boundary repair is asserted.
-/

namespace FourColor.TwoChordCap

open SimpleGraph Color CappedAnnulus
set_option backward.isDefEq.respectTransparency false

abbrev Core := Fin 10
abbrev Rigid := Fin 10
abbrev Free := Fin 8
abbrev Index := Core ⊕ (Rigid ⊕ Free)

def coreVertex : Core → Cap := ![11,10,9,8,7,1,0,6,5,4]
def rigidVertex : Rigid → Cap := ![2,3,12,13,14,15,16,17,18,19]
def freeVertex (j : Free) : Cap := ⟨20+j.val,by omega⟩
def freeParent : Free → Core := ![9,8,7,4,3,2,1,0]
def ofIndex : Index → Cap
  | .inl i => coreVertex i
  | .inr (.inl r) => rigidVertex r
  | .inr (.inr j) => freeVertex j

def coreGraph : SimpleGraph Core := graph.comap coreVertex
instance : DecidableRel coreGraph.Adj :=
  inferInstanceAs (DecidableRel (fun i j => graph.Adj (coreVertex i) (coreVertex j)))

def foldCore : Core → Fin 7 := ![0,1,2,6,5,3,4,2,1,0]
def foldedGraph : SimpleGraph (Fin 7) := coreGraph.map foldCore
instance : DecidableRel foldedGraph.Adj := by unfold foldedGraph; infer_instance

def parents : Fin 7 → Fin 2 → Fin 7 :=
  ![![0,0],![0,0],![0,1],![0,0],![2,3],![3,4],![2,5]]
theorem earlier_neighbours : ∀ u v : Fin 7, foldedGraph.Adj u v → v.val < u.val →
    v = parents u 0 ∨ v = parents u 1 := by decide +kernel
theorem edge_not_folded : ∀ i j : Core, coreGraph.Adj i j → foldCore i ≠ foldCore j := by
  decide +kernel

def palette : foldedGraph.Coloring (Fin 3) :=
  OrderedGreedyColouring.colouring foldedGraph parents earlier_neighbours
def liftPalette : Fin 3 → Color := ![c1,c2,c3]
theorem lift_injective : Function.Injective liftPalette := by decide +kernel
theorem lift_nonzero : ∀ i : Fin 3, liftPalette i ≠ c0 := by decide +kernel
private theorem shift_injective : ∀ a : Fin 3, Function.Injective (fun c : Fin 3 => c-a) := by
  decide +kernel

def coreField : coreGraph.Coloring Color := .mk
  (fun i => liftPalette (palette (foldCore i)-palette (foldCore 4))) (by
    intro i j edge same
    have equal := shift_injective _ (lift_injective same)
    exact palette.valid (SimpleGraph.map_adj_apply' edge (edge_not_folded i j edge)) equal)

theorem core_seven : coreField 4 = c1 := by
  change liftPalette (palette (foldCore 4)-palette (foldCore 4)) = c1
  rw [sub_self]
  rfl

theorem core_nonzero (i : Core) : coreField i ≠ c0 := by
  change liftPalette (palette (foldCore i)-palette (foldCore 4)) ≠ c0
  exact lift_nonzero _

def mirror (j : Free) : Free := ⟨7-j.val,by omega⟩
def freeAnchor : Free → Core := ![0,1,2,3,3,2,1,0]
theorem anchor_mirror : ∀ j : Free, freeAnchor (mirror j) = freeAnchor j := by decide +kernel
theorem anchor_fold : ∀ j : Free,
    foldCore (freeParent j) = foldCore (freeAnchor j) ∨ freeParent j = 4 := by decide +kernel
theorem free_parent_relation (j : Free) :
    coreField (freeParent j) = coreField (freeAnchor j) ∨ coreField (freeParent j) = c1 := by
  rcases anchor_fold j with same | same
  · exact Or.inl (congrArg (fun k : Fin 7 =>
      liftPalette (palette k-palette (foldCore 4))) same)
  · rw [same,core_seven]
    exact Or.inr rfl

def indexedAdj : Index → Index → Prop
  | .inl i,.inl j => coreGraph.Adj i j
  | .inl _,.inr (.inl _) | .inr (.inl _),.inl _ => True
  | .inl i,.inr (.inr j) | .inr (.inr j),.inl i => i = freeParent j
  | .inr (.inl _),.inr (.inr _) | .inr (.inr _),.inr (.inl _) => True
  | _,_ => False
instance : DecidableRel indexedAdj := by
  rintro (i | (r | j)) (k | (s | l)) <;> dsimp only [indexedAdj] <;> infer_instance

theorem edges_classified : ∀ p q : Index,
    graph.Adj (ofIndex p) (ofIndex q) → indexedAdj p q := by decide +kernel
theorem index_bijective : Function.Bijective ofIndex := by decide +kernel

noncomputable section

def indexEquiv : Index ≃ Cap := Equiv.ofBijective ofIndex index_bijective
private theorem fourth : ∀ a b c : Color, ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide +kernel
private def spare (a b c : Color) : Color := Classical.choose (fourth a b c)
private theorem spare_spec (a b c : Color) :
    spare a b c ≠ a ∧ spare a b c ≠ b ∧ spare a b c ≠ c := Classical.choose_spec (fourth a b c)
def freeValue (j : Free) : Color := spare c0 c1 (coreField (freeAnchor j))
theorem freeValue_spec (j : Free) :
    freeValue j ≠ c0 ∧ freeValue j ≠ c1 ∧ freeValue j ≠ coreField (freeParent j) := by
  have chosen := spare_spec c0 c1 (coreField (freeAnchor j))
  refine ⟨chosen.1,chosen.2.1,?_⟩
  rcases free_parent_relation j with equal | equal
  · rw [equal]; exact chosen.2.2
  · rw [equal]; exact chosen.2.1

theorem free_palindrome (j : Free) : freeValue (mirror j) = freeValue j := by
  unfold freeValue
  rw [anchor_mirror]


def indexValue : Index → Color
  | .inl i => coreField i
  | .inr (.inl _) => c0
  | .inr (.inr j) => freeValue j

theorem index_valid : ∀ p q : Index, indexedAdj p q → indexValue p ≠ indexValue q := by
  rintro (i | (r | j)) (k | (s | l)) edge
  all_goals simp only [indexedAdj] at edge
  all_goals simp only [indexValue]
  · exact coreField.valid edge
  · exact core_nonzero _
  · rw [edge]; exact (freeValue_spec l).2.2.symm
  · exact (core_nonzero _).symm
  · exact (freeValue_spec l).1.symm
  · rw [edge]; exact (freeValue_spec j).2.2
  · exact (freeValue_spec j).1

def capField : graph.Coloring Color := .mk (fun v => indexValue (indexEquiv.symm v)) (by
  intro u v edge
  apply index_valid
  apply edges_classified
  simpa only [show ofIndex = indexEquiv from rfl,indexEquiv.apply_symm_apply] using edge)

theorem capField_at (p : Index) : capField (ofIndex p) = indexValue p := by
  change indexValue (indexEquiv.symm (indexEquiv p)) = indexValue p
  rw [indexEquiv.symm_apply_apply]

theorem free_binary (j : Free) : High (freeValue j) := by
  have remaining : ∀ c : Color, c ≠ c0 → c ≠ c1 → High c := by decide +kernel
  exact remaining _ (freeValue_spec j).1 (freeValue_spec j).2.1

theorem core_unattached : ∀ i : Core, ∀ c : Column,
    ¬certified.attach false (coreVertex i) c := by decide +kernel
theorem free_attached_index : ∀ j : Free, ∀ c : Column,
    certified.attach false (freeVertex j) c → j = ⟨c.val/2,by omega⟩ := by decide +kernel

/-- Complete actual boundary incidences select observations of this
single cap field; the eight free values are not chosen independently. -/
theorem boundary_profile (v : Cap) (c : Column) (attached : certified.attach false v c) :
    capField v = c0 ∨ capField v = freeValue ⟨c.val/2,by omega⟩ := by
  rw [← indexEquiv.apply_symm_apply v] at attached ⊢
  generalize indexEquiv.symm v = p at *
  change certified.attach false (ofIndex p) c at attached
  change capField (ofIndex p) = c0 ∨ capField (ofIndex p) = freeValue ⟨c.val/2,by omega⟩
  simp only [capField_at]
  rcases p with i | (r | j)
  · exact (core_unattached i c attached).elim
  · exact Or.inl rfl
  · have h := free_attached_index j c attached
    exact Or.inr (congrArg freeValue h)

end
end FourColor.TwoChordCap
