import MettapediaFourColor.StraightTwoCost

/-!
# The equality case of the curvature count
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable {v w : W}

/-- The two neighbour sets are disjoint, and together they account
for precisely the pentagons. -/
structure Rings (G : SimpleGraph W) [G.LocallyFinite] (v w : W) : Prop where
  pent : ∀ a, G.degree a = 5 ↔ G.Adj v a ∨ G.Adj w a
  disjoint : ∀ a, G.Adj v a → ¬G.Adj w a

theorem rings [Fintype W] (geo : WheelGeometricDomain.Data R) (cover : Covered G)
    (all : ∀ a, 7 ≤ G.degree a → a = v ∨ a = w)
    (cap : G.degree v + G.degree w ≤ (Finset.univ.filter fun p => G.degree p = 5).card) :
    Rings G v w := by
  classical
  let A := G.neighborFinset v
  let B := G.neighborFinset w
  let P := Finset.univ.filter fun p => G.degree p = 5
  have sub : P ⊆ A ∪ B := by
    intro p hp
    have f : G.degree p = 5 := (Finset.mem_filter.mp hp).2
    have touch : Touch G p := by
      by_contra no
      obtain ⟨z,t,a,b⟩ := third geo cover f no v w
      exact (all z t.1).elim a b
    obtain ⟨z,e,d⟩ := touch
    apply Finset.mem_union.mpr
    rcases all z d with rfl|rfl
    · exact .inl ((G.mem_neighborFinset _ _).mpr e.symm)
    exact .inr ((G.mem_neighborFinset _ _).mpr e.symm)
  have size : (A ∪ B).card + (A ∩ B).card = G.degree v + G.degree w := by
    rw [Finset.card_union_add_card_inter]
    simp [A,B]
  have low : (A ∪ B).card + (A ∩ B).card ≤ P.card := size.le.trans cap
  have hi := Finset.card_le_card sub
  have eq : P = A ∪ B := Finset.eq_of_subset_of_card_le sub (by omega)
  have empty : A ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
  constructor
  · intro a
    have e : a ∈ P ↔ a ∈ A ∪ B := by rw [eq]
    simpa [P,A,B] using e
  intro a e f
  have both : a ∈ A ∩ B := Finset.mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr e,(G.mem_neighborFinset _ _).mpr f⟩
  rw [empty] at both
  exact Finset.notMem_empty a both

/-- Only neighbours of the second pole remain along the rim of the
first wheel. No assertion about more distant vertices is needed. -/
theorem Rings.outside (h : Rings G v w) (cov : Covered G)
    (all : ∀ a, 7 ≤ G.degree a → a = v ∨ a = w)
    (ne : y ≠ v) (far : ¬G.Adj v y) (l : G.Adj v x) (e : G.Adj x y) :
    G.Adj w y ∧ G.degree y = 5 := by
  have low : G.degree y ≤ 6 := by
    by_contra! hi
    have m := (all y hi).resolve_left ne
    subst y
    exact h.disjoint x l e.symm
  obtain ⟨z,t,b⟩ := cov ((h.pent x).mpr (.inl l)) e low
  have wy : G.Adj w y := by
    rcases all z b with rfl|rfl
    · exact (far t.symm).elim
    exact t.symm
  exact ⟨wy,(h.pent y).mpr (.inr wy)⟩

end
end FourColor.Augment.Local.Straight.Surround
