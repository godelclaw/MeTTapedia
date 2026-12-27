import Mettapedia.Combinatorics.WitnessRigidity.EdgeWidthDeletion

/-!
# Edge cost when the layer has extra states
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
open Matrix Finset Module
open scoped Classical

variable {K D X Y U V : Type*} [Field K] [Fintype D] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {b : ℕ}

noncomputable section

variable {F : D → X → Y → K} {P : D → U → K} {A : U → V → X → K} {Q : V → Y → K}
  {out : U → Finset V}

omit [Fintype X] [Fintype V] in
theorem many (h : Layer F P A Q out) (dim : Distance F b)
    {r q : ℕ} (size : Fintype.card D = r+1) (test : (Fintype.card U - r) * q < b) :
    r+1 ≤ (univ.filter (fun u => q < (out u).card)).card := by
  by_contra! a
  have p := width h dim (by omega)
  obtain ⟨s,e,_,f⟩ := exists_subsuperset_card_eq (subset_univ _)
    (show (univ.filter (fun u => q < (out u).card)).card ≤ r by omega)
    (by rw [card_univ]; omega)
  have g : ∀ u ∈ sᶜ, (out u).card ≤ q := by
    intro u v
    exact le_of_not_gt fun t => mem_compl.mp v (e (mem_filter.mpr ⟨mem_univ _,t⟩))
  have a1 := (deletion h dim s (by omega)).trans (sum_le_sum g)
  rw [sum_const,card_compl,f,smul_eq_mul] at a1
  omega

omit [Fintype X] [Fintype V] in
theorem tradeoff (h : Layer F P A Q out) (dim : Distance F b)
    {r : ℕ} (size : Fintype.card D = r+1) (pos : 0 < b) :
    b + r * ((b-1)/(Fintype.card U-r)+1) ≤ ∑ u, (out u).card := by
  let q := (b-1)/(Fintype.card U-r)
  have e : (Fintype.card U-r)*q < b := by
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  obtain ⟨s,sub,c⟩ := exists_subset_card_eq ((Nat.le_succ r).trans (many h dim size e))
  have a : ∑ _u ∈ s, (q+1) ≤ ∑ u ∈ s, (out u).card := by
    apply sum_le_sum
    intro u hu
    exact (mem_filter.mp (sub hu)).2
  rw [sum_const,c,smul_eq_mul] at a
  rw [← sum_compl_add_sum s]
  exact Nat.add_le_add (deletion h dim s (by omega)) a

end

end Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
