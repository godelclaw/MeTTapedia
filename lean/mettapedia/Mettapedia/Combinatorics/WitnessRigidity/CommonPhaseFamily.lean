import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseFold

/-!
# A size criterion for many outputs without duplicating negations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {F G : Pool X} {u v : X → ℕ}

def foldCost (d k : ℕ) := 2*((d+1)*(2^k-1)) - 2*k
def bound (d k b : ℕ) := count d k * b + foldCost d k

theorem shared (h : Builds (start S) U 0 s) (hu : ∀ x, u x < 2^k)
    (ht : cuts F u k ⊆ U) : Joint S F k (s + foldCost F.card k) := by
  obtain ⟨V,j,hj,hv,ho⟩ := unwind hu ht (h.sub (mem_union_right _ (by simp [constants])))
  exact ⟨k,s+j,V,le_rfl,by unfold foldCost; omega,by simpa using h.chain hv,ho⟩

theorem of_chart (h : Chart S F k b) : Joint S F k (bound F.card k b) := by
  obtain ⟨u,hu,ht⟩ := h
  have hc : ∀ p ∈ cuts F u k, Cheap (start S) p b := by
    intro p hp
    obtain ⟨f,hf,t,h₁,h₂,rfl⟩ := describe hp
    exact cheap_of_budget (ht _ hf _ h₁ h₂)
  obtain ⟨V,j,hj,hv,hr⟩ := fill_pool hc
  obtain ⟨i,a,T,hi,ha,hg,he⟩ := shared hv hu hr
  refine ⟨i,a,T,hi,ha.trans ?_,hg,he⟩
  exact Nat.add_le_add_right (hj.trans (Nat.mul_le_mul_right _ (cuts_count _ _ _))) _

theorem bound_le (d k b : ℕ) : bound d k b ≤ (d+1)*2^k*(b+2) := by
  rw [bound,Nat.mul_add,Nat.mul_comm _ 2]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_right
    rw [count,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add_left (Nat.sub_le _ _) _
  · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

variable {D : ℕ → Type*} (A B : (n : ℕ) → Pool (D n)) {qN : ℕ → ℕ}

theorem polynomial_iff (hlog : Poly (fun n => 2^(qN n))) (hsize : Poly (fun n => (B n).card)) :
    (∃ s, Poly s ∧ ∀ n, Joint (A n) (B n) (qN n) (s n)) ↔
    (∃ b, Poly b ∧ ∀ n, Chart (A n) (B n) (qN n) (b n)) := by
  have h₂ : Poly (fun _ => 2) := ⟨1,by intro n; simp⟩
  constructor
  · rintro ⟨s,hs,h⟩
    have hk : Poly qN := (hlog.times h₂).smaller fun n => by
      have hh := span_bound (qN n)
      rw [span,pow_succ] at hh
      exact hh.le
    exact ⟨_,hs.plus hk,fun n => to_chart (h n)⟩
  · rintro ⟨b,hb,h⟩
    have h₁ : Poly (fun _ => 1) := ⟨0,by simp⟩
    exact ⟨fun n => bound (B n).card (qN n) (b n),
      (((hsize.plus h₁).times hlog).times (hb.plus h₂)).smaller
      (fun _ => bound_le _ _ _),fun n => of_chart (h n)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
