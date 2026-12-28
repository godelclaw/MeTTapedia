import Mettapedia.Combinatorics.WitnessRigidity.NestedCostForward

/-!
# Compiling many tests into a single circuit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NestedCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {u v : X → ℕ}

def Ready (S : Pool X) (u : X → ℕ) (n : ℕ) :=
  ∀ t, 0 < t → t < n → threshold u t ∈ S

def Cheap (S : Pool X) (f : X → Bool) (b : ℕ) :=
  ∃ V j, j ≤ b ∧ Builds S V 0 j ∧ f ∈ V

theorem cheap_of_budget (h : Budget S f 0 b) : Cheap (start S) f b := by
  obtain ⟨i,j,hi,hj,V,hv,hf⟩ := h
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact ⟨V,j,hj,hv,hf⟩

theorem fill_aux (h : ∀ t, 0 < t → t < n+1 → Cheap S (threshold u t) b) :
    ∃ V j, j ≤ n*b ∧ Builds S V 0 j ∧ Ready V u (n+1) := by
  induction n with
  | zero => exact ⟨_,0,Nat.zero_le _,.stop _,fun t h₁ h₂ => by omega⟩
  | succ n ih =>
    obtain ⟨V,j,hj,hv,hr⟩ := ih (fun t h₁ h₂ => h t h₁ (by omega))
    obtain ⟨W,a,ha,hw,he⟩ := h (n+1) (by omega) (by omega)
    obtain ⟨T,ht,hsub⟩ := hw.enlarge hv.sub
    refine ⟨T,j+a,by rw [Nat.succ_mul]; omega,hv.chain ht,?_⟩
    intro t h₁ h₂
    by_cases hh : t = n+1
    · subst t
      exact hsub he
    exact ht.sub (hr _ h₁ (by omega))

theorem fill (hn : 0 < n) (h : ∀ t, 0 < t → t < n → Cheap S (threshold u t) b) :
    ∃ V j, j ≤ (n-1)*b ∧ Builds S V 0 j ∧ Ready V u n := by
  cases n with
  | zero => omega
  | succ n => exact fill_aux h

theorem assemble (hn : 0 < n) (h : Tests S u n b) :
    ∃ V j, j ≤ (n-1)*b ∧ Builds (start S) V 0 j ∧ Ready V u n :=
  fill hn fun t ht ht' => cheap_of_budget (h t ht ht')

theorem mux (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) :
    Cheap S (binary false (binary true p q) r) 2 := by
  exact ⟨_,2,le_rfl,.bin true hp hq (.bin false (mem_insert_self _ _)
    (mem_insert_of_mem hr) (.stop _)),mem_insert_self _ _⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.NestedCost
