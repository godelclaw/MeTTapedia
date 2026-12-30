import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCompare

/-!
# Internal cycles of length at least three cannot cancel the skew
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {H I : Type*}

namespace Frame

variable [Fintype X] (F : Frame X H) {A d : ℝ}

omit [Fintype X] in
theorem internal (C : Cycle R) (hg : ∀ i : ↥C.nodes, F.group i = F.group (C.step i))
    (hl : ∀ i, C.step (C.step i) ≠ i) :
    ∑ i : ↥C.nodes, F.skew i (C.step i) ≠ 0 := by
  let _ : Nonempty ↥C.nodes := C.alive.to_subtype
  let e (i : ↥C.nodes) := F.index i (C.step i)
  have he : Function.Injective e := by
    intro x y heq
    have hh := C.const (fun i => F.group i) (fun i => (hg i).symm) x y
    rcases F.separate _ _ _ _ (hg x) (hg y) hh heq with he|⟨ha,hb⟩
    · exact Subtype.ext he.1
    have ht : C.step x = y := Subtype.ext hb
    exact (hl x (by rw [ht]; exact Subtype.ext ha.symm)).elim
  exact signed_sum he (fun i => F.unit _ _ (hg i)
    (fun h => C.moves i (Subtype.ext h.symm)))

theorem weight_split (C : Cycle R) (hg : ∀ i : ↥C.nodes, F.group i = F.group (C.step i))
    (A d : ℝ) :
    C.weight (F.price A d) = C.weight (F.base d) +
      scale X A * (↑(∑ i : ↥C.nodes, F.skew i (C.step i)) : ℝ) := by
  rw [Cycle.weight,Cycle.weight,Int.cast_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [price,ite_eq_left (hg i)]

theorem weight_bound (C : Cycle R) (ha : 2 ≤ A) (hd : 0 < d) (hu : d ≤ A) :
    |C.weight (F.base d)| ≤ Fintype.card X * A := by
  rw [Cycle.weight]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun (i : ↥C.nodes) _ => F.base_abs ha hd hu i (C.step i))).trans
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ C.nodes) (by linarith)

theorem double (C : Cycle R) (u : ↥C.nodes) (he : C.step (C.step u) = u)
    (hg : F.group u = F.group (C.step u)) (A d : ℝ) :
    C.weight (F.price A d) = 2*F.base d u (C.step u) := by
  have hh : (univ : Finset ↥C.nodes) = {u,C.step u} := by
    ext i
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    refine C.connected (fun i => i = u ∨ i = C.step u) ⟨u,.inl rfl⟩ ?_ i
    rintro i (rfl|rfl)
    · exact .inr rfl
    exact .inl he
  rw [Cycle.weight,hh,sum_pair (C.moves u).symm,he,F.round_trip hg]

theorem signs (C : Cycle R) (ha : 2 ≤ A) :
    SameSign (C.weight (F.price A 1)) (C.weight (F.price A A)) := by
  by_cases hg : ∀ i : ↥C.nodes, F.group i = F.group (C.step i)
  · by_cases hl : ∀ i, C.step (C.step i) ≠ i
    · rw [F.weight_split C hg,F.weight_split C hg]
      exact signed_cost (by positivity) (by linarith)
        (F.weight_bound C ha (by norm_num) (by linarith))
        (F.weight_bound C ha (by linarith) le_rfl) (F.internal C hg hl)
    push Not at hl
    obtain ⟨i,hi⟩ := hl
    have hn : i.val ≠ (C.step i).val := fun h => C.moves i (Subtype.ext h.symm)
    rw [F.double C i hi (hg i),F.double C i hi (hg i)]
    by_cases h : F.good i (C.step i)
    · simp [base,hn,h,SameSign]
    left
    simp only [base,ite_eq_right hn,ite_eq_right h]
    constructor <;> linarith
  push Not at hg
  obtain ⟨i,hi⟩ := hg
  exact .inl ⟨F.crossing ha (by norm_num) C i hi,F.crossing ha (by linarith) C i hi⟩

end Frame
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
