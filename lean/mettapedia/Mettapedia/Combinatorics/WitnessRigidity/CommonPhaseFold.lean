import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseCuts

/-!
# Folding all outputs with the same complemented test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {F G : Pool X} {u v : X → ℕ}

theorem tag_half (u : X → ℕ) (f : X → Bool) (k : ℕ) :
    tag (half (2^k) u) f = half (span k) (tag u f) := by
  funext x
  simp only [half,tag,span,pow_succ]
  cases f x <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> split <;> split <;> omega

theorem middle (u : X → ℕ) (f : X → Bool) (k : ℕ) :
    threshold (tag u f) (span k) = threshold u (2^k) := by
  rw [span,pow_succ,mul_comm,even_cut]

theorem reduce (hu : ∀ x, u x < 2^(k+1)) (h : cuts F u (k+1) ⊆ S)
    (hz : (fun _ => false) ∈ S) :
    ∃ V j, j ≤ 2 * count F.card k ∧ Builds S V 1 j ∧ cuts F (half (2^k) u) k ⊆ V := by
  let U := insert (GateBudget.flip (threshold u (2^k))) S
  have hp : 0 < 2^k := pow_pos (by decide) _
  have hm : threshold u (2^k) ∈ S := h (mem_union_left _
    (mem_image_of_mem _ (mem_Ico.mpr ⟨hp,by rw [pow_succ]; omega⟩)))
  have he : ∀ p ∈ cuts F (half (2^k) u) k, Cheap U p 2 := by
    intro p hp'
    obtain ⟨f,hf,t,ht,ht',rfl⟩ := describe hp'
    rw [tag_half,half_step,middle]
    refine mux (mem_insert_self _ _) (mem_insert_of_mem (inside hu h hz hf ht ?_))
      (mem_insert_of_mem (inside hu h hz hf (by omega) ?_)) <;> rw [twice] <;> omega
  obtain ⟨V,j,hj,hv,hr⟩ := fill_pool he
  rw [mul_comm] at hj
  exact ⟨V,j,hj.trans (Nat.mul_le_mul_left _ (cuts_count _ _ _)),.inv hm hv,hr⟩

theorem ground (hu : ∀ x, u x < 2^0) (h : cuts F u 0 ⊆ S) : F ⊆ S := by
  intro f hf
  have he : threshold (tag u f) (2*0+1) = f := by
    funext x
    have hh : u x < 1 := hu x
    rw [Bool.eq_iff_iff,threshold,decide_eq_true_eq,tag,show u x = 0 by omega]
    cases f x <;> decide
  apply h
  exact mem_union_right _ (mem_biUnion.mpr ⟨f,hf,mem_image.mpr
    ⟨0,mem_range.mpr (by decide),he⟩⟩)

theorem unwind (hu : ∀ x, u x < 2^k) (h : cuts F u k ⊆ S)
    (hz : (fun _ => false) ∈ S) :
    ∃ V j, j + 2*k ≤ 2*((F.card+1)*(2^k-1)) ∧ Builds S V k j ∧ F ⊆ V := by
  induction k generalizing S u with
  | zero => exact ⟨S,0,Nat.zero_le _,.stop _,ground hu h⟩
  | succ k ih =>
    obtain ⟨T,a,ha,ht,hr⟩ := reduce hu h hz
    simp only [pow_succ,mul_two] at hu ⊢
    obtain ⟨V,b,hb,hv,he⟩ := ih (half_lt hu) hr (ht.sub hz)
    refine ⟨V,a+b,?_,by simpa [Nat.add_comm] using ht.chain hv,he⟩
    have hp : 0 < 2^k := pow_pos (by decide) _
    rw [show 2^k + 2^k - 1 = (2^k-1) + 2^k by omega,
      Nat.mul_add (F.card+1),Nat.add_mul F.card 1 (2^k),one_mul]
    unfold count at ha
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
