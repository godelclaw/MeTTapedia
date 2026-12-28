import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseEncode

/-!
# Counting the common even cuts only once
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {F G : Pool X} {u v : X → ℕ}

def cuts (F : Pool X) (u : X → ℕ) (k : ℕ) : Pool X :=
  (Ico 1 (2^k)).image (threshold u) ∪
    F.biUnion fun f => (range (2^k)).image fun i => threshold (tag u f) (2*i+1)

def count (d k : ℕ) := 2^k - 1 + d * 2^k

theorem cuts_count (F : Pool X) (u : X → ℕ) (k : ℕ) :
    (cuts F u k).card ≤ count F.card k := by
  apply (card_union_le _ _).trans
  refine Nat.add_le_add (card_image_le.trans (by rw [Nat.card_Ico])) ?_
  apply card_biUnion_le_card_mul
  intro f _
  exact card_image_le.trans (le_of_eq (card_range _))

theorem even_cut (u : X → ℕ) (f : X → Bool) (t : ℕ) :
    threshold (tag u f) (2*t) = threshold u t := by
  funext x
  rw [Bool.eq_iff_iff,threshold,threshold,decide_eq_true_eq,decide_eq_true_eq,tag]
  cases f x <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem blank_cut (u : X → ℕ) (t : ℕ) :
    threshold (tag u (fun _ => false)) t = threshold u ((t+1)/2) := by
  funext x
  rw [Bool.eq_iff_iff,threshold,threshold,decide_eq_true_eq,decide_eq_true_eq,tag,Bool.toNat_false]
  omega

theorem inside (hu : ∀ x, u x < 2^k) (hs : cuts F u k ⊆ S) (hz : (fun _ => false) ∈ S)
    (hf : f ∈ insert (fun _ => false) F) (ht : 0 < t) (ht' : t < span k) :
    threshold (tag u f) t ∈ S := by
  rw [span,pow_succ] at ht'
  rcases mem_insert.mp hf with rfl|hf
  · rw [blank_cut]
    by_cases h : (t+1)/2 < 2^k
    · exact hs (mem_union_left _ (mem_image_of_mem _ (mem_Ico.mpr ⟨by omega,h⟩)))
    have he : threshold u ((t+1)/2) = fun _ => false := by
      funext x
      have := hu x
      rw [threshold,decide_eq_false_iff_not]
      omega
    rwa [he]
  apply hs
  by_cases he : t = 2*(t/2)
  · rw [he,even_cut]
    exact mem_union_left _ (mem_image_of_mem _ (mem_Ico.mpr ⟨by omega,by omega⟩))
  exact mem_union_right _ (mem_biUnion.mpr ⟨f,hf,mem_image.mpr
    ⟨t/2,mem_range.mpr (by omega),congrArg (threshold _) (by omega)⟩⟩)

theorem describe (h : p ∈ cuts F u k) :
    ∃ f ∈ insert (fun _ => false) F, ∃ t, 0 < t ∧ t < span k ∧ p = threshold (tag u f) t := by
  rw [span,pow_succ]
  rcases mem_union.mp h with h|h
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨_,_⟩ := mem_Ico.mp ht
    exact ⟨_,mem_insert_self _ _,2*t,by omega,by omega,(even_cut _ _ _).symm⟩
  obtain ⟨f,hf,h'⟩ := mem_biUnion.mp h
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h'
  rw [mem_range] at ht
  exact ⟨f,mem_insert_of_mem hf,2*t+1,by omega,by omega,rfl⟩

theorem fill_pool (h : ∀ p ∈ F, Cheap S p b) :
    ∃ V j, j ≤ F.card*b ∧ Builds S V 0 j ∧ F ⊆ V := by
  induction F using Finset.induction_on with
  | empty => exact ⟨_,0,Nat.zero_le _,.stop _,empty_subset _⟩
  | @insert f F hf ih =>
    obtain ⟨V,j,hj,hv,hr⟩ := ih (fun p hp => h _ (mem_insert_of_mem hp))
    obtain ⟨W,a,ha,hw,he⟩ := h _ (mem_insert_self _ _)
    obtain ⟨T,ht,hsub⟩ := hw.enlarge hv.sub
    rw [card_insert_of_notMem hf,Nat.succ_mul]
    exact ⟨T,j+a,by omega,hv.chain ht,insert_subset (hsub he) (hr.trans ht.sub)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
