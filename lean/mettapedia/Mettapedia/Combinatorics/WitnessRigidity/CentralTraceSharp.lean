import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceSplits

/-!
# A linear loss in the sum of ranks is unavoidable
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

theorem nonzero_layers {f : Fin a → Word E n → R} (p : Layered f s)
    (nz : ∃ i x, f i x ≠ 0) : n+1 ≤ s := by
  induction p with
  | stop => exact le_rfl
  | @step n a b t f g M _ eq ih =>
    obtain ⟨i,x,h⟩ := nz
    have ne : ∃ j y, g j y ≠ 0 := by
      by_contra! e
      apply h
      have u := eq i (x 0) (Fin.tail x)
      rw [PrefixRank.cons,Fin.cons_self_tail] at u
      simp [u,e]
    have ha := i.isLt
    have := ih ne
    omega

theorem length_le {f : List E → R} (p : Traces n f s) (nz : f ≠ 0) : n+1 ≤ s := by
  obtain ⟨g,hg,rfl⟩ := p
  apply nonzero_layers hg
  by_contra! h
  have e : g = fun _ => 0 := funext (h 0)
  apply nz
  rw [e]
  exact funext collect_zero

theorem count_sum (m k : ℕ) :
    total (m+k) (fun i => count m i (m+k-i)) = (m+1)*(k+1) := by
  let a := fun i : ℕ => min i m + 1
  let b := fun i : ℕ => i-k
  have e : total (m+k) (fun i => count m i (m+k-i)) +
      (∑ i ∈ range (m+k+1), b i) = ∑ i ∈ range (m+k+1), a i := by
    unfold total
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold a b count
    omega
  have aSum : (∑ i ∈ range (m+k+1), a i) =
      (∑ i ∈ range m, (i+1)) + (k+1)*(m+1) := by
    rw [add_assoc,sum_range_add]
    congr 1
    · exact sum_congr rfl fun i hi => by
        simp [a,min_eq_left (le_of_lt (mem_range.mp hi))]
    · simp [a]
  have bSum : (∑ i ∈ range (m+k+1), b i) = ∑ i ∈ range m, (i+1) := by
    rw [show m+k+1 = k+1+m by omega,sum_range_add]
    have z : (∑ i ∈ range (k+1), b i) = 0 := sum_eq_zero fun i hi => by
      rw [mem_range] at hi
      unfold b
      omega
    rw [z,zero_add]
    exact sum_congr rfl fun i _ => by unfold b; omega
  rw [aSum,bSum,Nat.mul_comm (k+1)] at e
  omega

theorem sharp [Nontrivial R] (u : List E) (k : ℕ) :
    ∃ w, Minimum (u.length+k) (atom R u) (u.length+k+1) w ∧
      total (u.length+k) w = (u.length+1)*(k+1) := by
  refine ⟨fun i => count u.length i (u.length+k-i),⟨⟨monomial u k,?_⟩,?_⟩,count_sum _ _⟩
  · intro t h
    apply length_le h
    intro e
    simpa [atom] using congrFun e u
  · exact fun _ => ⟨sufficient u,fun _ => required u⟩

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
