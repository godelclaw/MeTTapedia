import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsRatio

/-!
# Summing the failures for a fixed number of vertices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


variable [Fintype V] {σ : Wiring V} {U : Finset (Vertex V)} {s k : ℕ}

def badSize (V : Type*) [Fintype V] (s : ℕ) :=
  ((univ : Finset (Vertex V)).powersetCard s).biUnion violates

theorem bad_size (V : Type*) [Fintype V] (hp : 0 < Fintype.card V)
    (hs : dilation*s ≤ Fintype.card V) :
    8^s * (badSize V s).card ≤ Fintype.card (Wiring V) := by
  let m := Fintype.card V
  let N := Fintype.card (Wiring V)
  let X := (univ : Finset (Vertex V)).powersetCard s
  have hh : (badSize V s).card * m^cutoff s ≤
      (m+m).choose s * (2^(100*s) * (N * (2*s)^cutoff s)) := by
    have hc : X.card = (m+m).choose s := by simp [X,Vertex,m]
    rw [← hc]
    apply union_bound X violates
    intro U hU
    have he := (mem_powersetCard.mp hU).2
    rw [← he]
    exact violates_bound U (by rw [he];exact (Nat.mul_le_mul_right _ dilation_ge).trans hs)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp (cutoff s))
  rw [Nat.mul_assoc]
  calc
    _ ≤ 8^s * ((m+m).choose s * (2^(100*s) * (N * (2*s)^cutoff s))) :=
      Nat.mul_le_mul_left _ hh
    _ = N * (8^s * ((m+m).choose s * (2^(100*s) * (2*s)^cutoff s))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (size_estimate hs)

theorem geometric (k : ℕ) (f : ℕ → ℕ) (N : ℕ)
    (h : ∀ i < k, 8^(i+1) * f i ≤ N) : 7 * (∑ i ∈ range k, f i) ≤ N := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have ht := ih (fun i => 8 * f (i+1)) (by
      intro i hi
      rw [← mul_assoc,← pow_succ]
      exact h (i+1) (by omega))
    rw [← mul_sum] at ht
    have hz : 8 * f 0 ≤ N := h 0 (by omega)
    rw [sum_range_succ']
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
