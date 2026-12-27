import MettapediaFourColor.LocalPortArcRule

/-!
# Expose the fifth neighbour of a pentagonal hub
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Wheel Fin.NatCast
include geo in
theorem orient_four {a b c d : W} (dp : G.degree p = 5)
    (pa : G.Adj p a) (pb : G.Adj p b) (pc : G.Adj p c) (pd : G.Adj p d)
    (da : G.degree a = 5) (db : G.degree b = 5) (dc : G.degree c = 5) (dd : G.degree d = 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ e : G.Dart, e.fst = p ∧
      ∀ i : Index 0, i ≠ Arc.last 0 → G.degree (petal R e (-i)) = 5 := by
  classical
  let S : Finset W := {a,b,c,d}
  have sub : S ⊆ G.neighborFinset p := by
    intro x h
    rw [G.mem_neighborFinset]
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  have card : S.card = 4 := by simp [S,ab,ac,ad,bc,bd,cd]
  have size : (G.neighborFinset p).card = 5 := (G.card_neighborFinset_eq_degree p).trans dp
  obtain ⟨u,hu,off⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (G.neighborFinset p).card by omega)
  have total : insert u S = G.neighborFinset p := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hu sub) (by rw [Finset.card_insert_of_notMem off,size,card])
  let t : G.Dart := ⟨(p,u),(G.mem_neighborFinset _ _).mp hu⟩
  let e := R.vertexRotation.symm t
  have eq : R.vertexRotation e = t := Equiv.apply_symm_apply _ _
  have fst : e.fst = p := (R.vertexRotation_fst e).symm.trans (congrArg (·.fst) eq)
  have last : petal R e (-Arc.last 0) = u := by
    rw [Arc.neg_last]
    change ((R.vertexRotation ^ (1 : ℕ)) e).snd = u
    rw [pow_one,eq]
  refine ⟨e,fst,?_⟩
  intro i hi
  have good : petal R e (-i) ≠ u := fun h =>
    hi (neg_injective (petal_injective R e geo.cyclic (n := 0)
      (by rw [fst,dp]) (h.trans last.symm)))
  have mem : petal R e (-i) ∈ G.neighborFinset p := by
    rw [G.mem_neighborFinset,← fst]
    exact petal_adjacent _ _ _
  rw [← total,Finset.mem_insert] at mem
  have j := mem.resolve_left good
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at j
  rcases j with h|h|h|h <;> rw [h] <;> assumption

end
end FourColor.Augment.Local.Straight.Surround
