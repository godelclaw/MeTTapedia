import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetCube

/-!
# The binary gate lower bound specialized to bipartite perfect matching
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {I : Type*}

def matching (x : I × I → Bool) : Bool :=
  decide (∃ σ : Equiv.Perm I, ∀ i, x (i,σ i) = true)

theorem matching_iff (x : I × I → Bool) :
    matching x = true ↔ ∃ σ : Equiv.Perm I, ∀ i, x (i,σ i) = true := by
  simp [matching]

theorem matching_mono : Monotone (matching (I := I)) := by
  intro x y he
  apply Bool.le_iff_imp.mpr
  rw [matching_iff,matching_iff]
  rintro ⟨σ,h⟩
  exact ⟨σ,fun i => Bool.le_iff_imp.mp (he _) (h i)⟩

theorem matching_sensitive : Sensitive (matching (I := I)) := by
  rintro ⟨i,j⟩
  let σ := Equiv.swap i j
  let x : I × I → Bool := fun p => decide (σ p.1 = p.2)
  let y : I × I → Bool := fun p => decide (p ≠ (i,j)) && x p
  have hx : matching x = true := (matching_iff _).mpr ⟨σ,fun k => by simp [x]⟩
  refine ⟨x,y,?_,fun p hp => by simp [y,hp]⟩
  intro he
  obtain ⟨τ,hτ⟩ := (matching_iff _).mp (he.symm.trans hx)
  have hc := hτ i
  simp [x,y,σ] at hc
  exact hc.1 hc.2.symm

variable [Fintype I] [Nonempty I]

def bipartite (I : Type*) [Fintype I] [Nonempty I] : Full (I × I → Bool) :=
  cube matching matching_mono matching_sensitive
    (by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨_,h⟩ := (matching_iff _).mp h
      exact Bool.false_ne_true (h (Classical.arbitrary I)))
    ((matching_iff _).mpr ⟨Equiv.refl _,fun _ => rfl⟩)

theorem bipartite_width : (bipartite I).width = Fintype.card I ^ 2 := by
  change Fintype.card (I × I) = _
  rw [Fintype.card_prod,sq]

theorem matching_bound (t : Rule) {L k i n : ℕ}
    (h : ∀ ⦃j⦄, Cost (bits (I × I)) matching 0 j → L ≤ j)
    (hi : i ≤ k) (hc : Cost (copies t (bipartite I) k).raw
      (copies t (bipartite I) k).out i n) :
    L + 2^(k+1) * (Fintype.card I ^ 2) ≤ n + 2 * Fintype.card I ^ 2 := by
  have ha := additive t (bipartite I) h hi hc
  have hw := copies_width t (bipartite I) k
  rw [bipartite_width] at ha hw
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
