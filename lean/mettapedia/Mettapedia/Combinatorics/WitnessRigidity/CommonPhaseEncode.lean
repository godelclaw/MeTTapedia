import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseModel

/-!
# Simultaneous branching keeps the high bits of every output rank equal
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {F G : Pool X} {u v : X → ℕ}

theorem branch_all {W : Pool (X × Bool)} (h : Builds (exposed U) W k b) (d : Bool) :
    Joint U (pull (setBit d) W) k b := by
  obtain ⟨_,_,hl,hj,hg,_⟩ := h.transfer (setBit d)
  obtain ⟨_,hv,he⟩ := hg.enlarge (set_pull d U)
  exact ⟨_,_,_,hl,hj,hv,he⟩

theorem chart_pair (g : Builds (insert (GateBudget.flip p) U) T k b) :
    ∃ L R, Joint U L k b ∧ Joint U R k b ∧
      ∀ f ∈ T, ∃ l ∈ L, ∃ r ∈ R, ∀ x, f x = if p x then r x else l x := by
  have hc : Covers p (insert (GateBudget.flip p) U) (exposed U) := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact ⟨_,mem_insert_self _ _,rfl⟩
    exact ⟨_,mem_insert_of_mem (copied_mem hq),rfl⟩
  obtain ⟨W,hw,he⟩ := hc.lift g
  refine ⟨_,_,branch_all hw true,branch_all hw false,?_⟩
  intro f hf
  obtain ⟨w,hw',rfl⟩ := he f hf
  refine ⟨_,pull_wire _ hw',_,pull_wire _ hw',?_⟩
  intro x
  cases hx : p x <;> simp [honest,setBit,hx]

theorem chart_stack {L R : Pool X} (h : Builds (start S) U 0 a) (hp : p ∈ U)
    (hl : Chart U L k b) (hr : Chart U R k b)
    (he : ∀ f ∈ F, ∃ l ∈ L, ∃ r ∈ R, ∀ x, f x = if p x then r x else l x) :
    Chart S F (k+1) (a+b+1) := by
  obtain ⟨u,hu,hl⟩ := hl
  obtain ⟨v,hv,hr⟩ := hr
  refine ⟨stack p u v (2^k),fun x => by rw [pow_succ,mul_two]; exact stack_lt p hu hv x,?_⟩
  intro f hf
  have hcase : ∃ l ∈ insert (fun _ => false) L, ∃ r ∈ insert (fun _ => false) R,
      ∀ x, f x = if p x then r x else l x := by
    rcases mem_insert.mp hf with rfl|hf
    · exact ⟨_,mem_insert_self _ _,_,mem_insert_self _ _,fun _ => by simp⟩
    obtain ⟨l,h₁,r,h₂,e⟩ := he _ hf
    exact ⟨l,mem_insert_of_mem h₁,r,mem_insert_of_mem h₂,e⟩
  obtain ⟨l,h₁,r,h₂,e⟩ := hcase
  rw [tag_stack e,twice]
  exact stack_tests h hp (tag_lt hu _) (hl _ h₁) (hr _ h₂)

theorem to_chart (h : Joint S F k s) : Chart S F k (s+k) := by
  induction k generalizing S F s with
  | zero =>
    obtain ⟨i,j,T,hi,hj,hc,he⟩ := h
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact (chart_zero hc he).more le_rfl (by omega)
  | succ k ih =>
    obtain ⟨i,j,T,hi,hj,ht,hf⟩ := h
    cases i with
    | zero => exact (chart_zero ht hf).more (Nat.zero_le _) (by omega)
    | succ i =>
      obtain ⟨U,p,a,b,hu,hp,hb,rfl⟩ := ht.first
      obtain ⟨l,r,⟨x,y,V,h₁,h₂,g₁,d₁⟩,⟨w,z,W,h₃,h₄,g₂,d₂⟩,he⟩ := chart_pair hb
      have hl := ih (F := l) (s := b) ⟨x,y,V,by omega,h₂,g₁,d₁⟩
      have hr := ih (F := r) (s := b) ⟨w,z,W,by omega,h₄,g₂,d₂⟩
      exact (chart_stack hu hp hl hr (fun f ha => he f (hf ha))).more le_rfl (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
