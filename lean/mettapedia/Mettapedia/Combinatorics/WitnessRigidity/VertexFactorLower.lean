import Mettapedia.Combinatorics.WitnessRigidity.VertexFactorRay

/-!
# Full degree and irreducibility force two internal states

A single vertex at a proper cut makes the output a product. If
one factor is a unit the other has insufficient degree.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexFactor
open Finset Matrix PrefixRank Polynomial CentralTrace
open scoped Classical

variable {E K : Type*} [Field K] {n a b s t i j : ℕ}

noncomputable section

theorem boundary {p : K[X]} (ir : Irreducible p)
    (degree : p.natDegree = i + (n+1)) (l r : Fin a → K[X])
    (dl : ∀ j, (l j).natDegree ≤ i) (dr : ∀ j, (r j).natDegree ≤ n+1)
    (e : p = ∑ j, l j * r j) :
    (if i = 0 then 1 else 2) ≤ a := by
  cases a with
  | zero =>
    simp at e
    exact (ir.ne_zero e).elim
  | succ a =>
    cases a with
    | succ a => split <;> omega
    | zero =>
      rw [Fin.sum_univ_one] at e
      have h := natDegree_mul_le (p := l 0) (q := r 0)
      rw [← e,degree] at h
      have := dl 0
      have h' := dr 0
      rcases ir.isUnit_or_isUnit e with u|u
      · rw [natDegree_eq_zero_of_isUnit u] at h
        split <;> omega
      · rw [natDegree_eq_zero_of_isUnit u] at h
        omega

theorem suffix (x : E) {f : Fin a → Word (Option E) n → K}
    (prog : Layered f s) {p : K[X]} (ir : Irreducible p)
    (degree : p.natDegree = i+n) (c : Fin a → K[X])
    (dc : ∀ j, (c j).natDegree ≤ i) (e : p = ∑ j, c j * project x (f j)) :
    2*n + (if i = 0 then 0 else 1) ≤ s := by
  induction prog generalizing i with
  | stop => split <;> omega
  | @step n a b t f g M next eq ih =>
    have h := boundary ir degree c (fun j => project x (f j)) dc
      (fun j => ray_degree x (collect (f j))) e
    let d (k : Fin b) := ∑ j, c j * edge x M j k
    have dd (k) : (d k).natDegree ≤ i+1 := by
      apply natDegree_sum_le_of_forall_le
      exact fun j _ => natDegree_mul_le.trans (Nat.add_le_add (dc j) (edge_degree _ _ _ _))
    have ee : p = ∑ k, d k * project x (g k) := by
      rw [e]
      simp only [project_step x M eq, Finset.mul_sum,d,sum_mul,mul_assoc]
      exact sum_comm
    have tail := ih (i := i+1) (by omega) d dd ee
    split_ifs at * <;> omega

theorem size (x : E) {f : List E → K} (prog : Traces n f s)
    (ir : Irreducible (ray x n f)) (degree : (ray x n f).natDegree = n) :
    2*n ≤ s := by
  obtain ⟨g,hg,rfl⟩ := prog
  simpa using suffix (i := 0) x hg ir (by simpa using degree)
    (fun _ => 1) (by simp) (by simp [project])

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexFactor
