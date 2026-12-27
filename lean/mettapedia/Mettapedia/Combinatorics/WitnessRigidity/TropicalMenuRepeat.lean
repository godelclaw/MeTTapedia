import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuTensor
import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuDiscrete

/-!
# Eliminating row adjustments at a linear loss on repeated observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
open Finset Priced SpokeFit PatternRate CostDual
open scoped Classical

variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {q : I → ℝ} {ε : ℝ} {n m k : ℕ}
variable [Fintype W] [Fintype I]

omit [Fintype I] [Fintype W] in
theorem Local.power (a : Local R p w x q) (n : ℕ) :
    Local (repeatTest R n) (total p n)
      (fun u : Fin n → I => w ∘ u) (fun u => x ∘ u) (fun u => ∑ i, q (u i)) := by
  refine ⟨fun u i => a.1 (u i),fun u v ok ne => ?_⟩
  have diff : ∃ i, v i ≠ u i := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨i,h⟩ := diff
  simp only [total,Function.comp_apply,← sum_add_distrib]
  exact sum_lt_sum (fun j _ => a.weak (u j) (v j) (ok j)) ⟨i,mem_univ _,a.2 _ _ (ok i) h⟩

theorem Local.levels {c : I → Fin (k+1)} (a : Local R p w x (fun i => (c i).val * ε)) (n : ℕ) :
    Fintype.card I ^ n ≤ (n*k+1) * copies R p n := by
  have pw := a.power n
  by_contra! lt
  have cmp : (univ : Finset (Fin (n*k+1))).card * copies R p n <
      (univ : Finset (Fin n → I)).card := by simpa [Fintype.card_fun] using lt
  obtain ⟨b,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun u _ => mem_univ (level c n u)) cmp
  let s := univ.filter (fun u => level c n u = b)
  have tied (u : s) : ∑ i, (c (u.val i)).val * ε = b.val * ε := by
    rw [← sum_mul,← Nat.cast_sum]
    exact congrArg (fun z : Fin (n*k+1) => z.val * ε) (mem_filter.mp u.property).2
  have keep : Local (repeatTest R n) (total p n)
      (fun u : s => w ∘ u.val) (fun u => x ∘ u.val) 0 := by
    refine ⟨fun u => pw.1 _,fun i j e ne => ?_⟩
    have le := pw.2 i.val j.val e (fun h => ne (Subtype.ext h))
    dsimp only at le
    rw [tied i,tied j] at le
    simpa using le
  exact many.not_ge (by simpa only [Fintype.card_coe,s,copies] using keep.bound)

theorem Minor.amplify (a : Minor R p w x) :
    ∃ k : ℕ, ∀ n : ℕ, Fintype.card I ^ n ≤ (n*k+1) * copies R p n := by
  obtain ⟨_,k,_,_,e⟩ := a.discrete
  exact ⟨k,e.levels⟩

omit [Fintype I] [Fintype W] in
theorem flatten_price (p : W → X → ℝ) (u : Fin m → Fin n → W) (x : Fin m → Fin n → X) :
    total p (m*n) (flatten W m n u) (flatten X m n x) = total (total p n) m u x := by
  unfold total
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [flatten]

omit [Fintype I] in
theorem flatten_copies (R : W → X → Prop) (p : W → X → ℝ) (m n : ℕ) :
    copies (repeatTest R n) (total p n) m ≤ copies R p (m*n) := by
  obtain ⟨w,x,a⟩ := realize (repeatTest (repeatTest R n) m) (total (total p n) m)
  have e : Local (repeatTest R (m*n)) (total p (m*n))
      (flatten W m n ∘ w) (flatten X m n ∘ x) 0 := by
    refine ⟨fun i => flatten_test.mpr (a.1 i),fun i j r ne => ?_⟩
    simp only [Function.comp_apply,flatten_price]
    exact a.2 i j (flatten_test.mp r) ne
  simpa only [copies,Fintype.card_fin] using e.bound

omit [Fintype I] in
theorem repeated (R : W → X → Prop) (p : W → X → ℝ) (n : ℕ) :
    ∃ k : ℕ, ∀ m : ℕ, tropical R p n ^ m ≤ (m*k+1) * copies R p (m*n) := by
  obtain ⟨_,_,a⟩ := maximal (repeatTest R n) (total p n)
  obtain ⟨k,e⟩ := a.amplify
  refine ⟨k,fun m => ?_⟩
  simpa only [tropical,Fintype.card_fin] using
    (e m).trans (Nat.mul_le_mul_left _ (flatten_copies R p m n))

end Mettapedia.Combinatorics.WitnessRigidity.TropicalMenu
