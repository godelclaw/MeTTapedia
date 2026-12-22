import Mettapedia.Combinatorics.WitnessRigidity.TriangularEnergy

/-!
# A member of the minor span controls every Jacobian kernel
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset MvPolynomial
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

theorem compare_rows (A M : Square k F) (s : Finset (Fin k))
    (h : ∀ i ∉ s, ∀ j, M i j = A i j) :
    #(cell A.mulVec 0) ≤ 3^#s * 3^(k-M.rank) := by
  let f (v : Point k) : s → F := fun i => M.mulVec v i
  let U := cell A.mulVec 0
  have t := sum_card_fiberwise_eq_card_filter U univ f
  rw [filter_true_of_mem (fun _ _ => mem_univ _)] at t
  change #U ≤ _
  rw [← t]
  have c : #(univ : Finset (s → F)) = 3^#s := by
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,size]
  rw [← c,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro b _
  let y (i : Fin k) := if a : i ∈ s then b ⟨i,a⟩ else 0
  refine le_trans (card_le_card ?_) (one_fibre M M.mulVec (fun _ _ => id) y)
  intro v r
  obtain ⟨l,u⟩ := mem_filter.mp r
  change v ∈ cell M.mulVec y
  apply in_cell.mpr
  ext i
  by_cases a : i ∈ s
  · rw [show y i = b ⟨i,a⟩ by simp [y,a]]
    exact congrFun u ⟨i,a⟩
  have e : M i = A i := funext (h i a)
  have w : A.mulVec v = 0 := in_cell.mp l
  change M i ⬝ᵥ v = _
  rw [e]
  simpa [y,a,Matrix.mulVec] using congrFun w i

theorem kernel_order {J : Square k (Test k)} {d : ℕ} {p : Test k}
    (i : p ∈ space J d) (x : Point k) (v : Power k)
    (u : (shift x p).coeff v ≠ 0) :
    #(cell ((eval x).mapMatrix J).mulVec 0) ≤ 3^d * 3^Finsupp.degree v := by
  induction i using Submodule.span_induction with
  | mem p a =>
    obtain ⟨M,s,rfl,_,e,rfl⟩ := a
    refine le_trans (compare_rows _ ((eval x).mapMatrix M) s ?_)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (det_order x M _ u)))
    intro a b c
    simp [RingHom.mapMatrix_apply,e a b c]
  | zero => simp at u
  | add a b _ _ h g =>
    by_cases q : (shift x a).coeff v = 0
    · exact g (by simpa [q] using u)
    exact h q
  | smul a b _ h =>
    rw [MvPolynomial.smul_eq_C_mul,map_mul,shift_C,coeff_C_mul] at u
    exact h (right_ne_zero_of_mul u)

theorem kernel_bound {L : Point k →ₗ[F] Point k} {H : Product k}
    {d : ℕ} {p : Test k} (i : p ∈ space (jacobian L H) d) (z : p ≠ 0) (x : Point k) :
    #(cell (derivative L H x) 0) ≤ 3^d * 3^ord p x := by
  obtain ⟨v,u,e⟩ := least z x
  have eq : ⇑(derivative L H x) = ((eval x).mapMatrix (jacobian L H)).mulVec :=
    funext fun v => (represents L H x v).symm
  rw [eq,← e]
  exact kernel_order i x v u

end Mettapedia.Combinatorics.WitnessRigidity.Minor
