import Mettapedia.Combinatorics.WitnessRigidity.NestedCostEncoding

/-!
# Every threshold costs at most one extra binary gate per negation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NestedCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {u v : X → ℕ}

theorem below (p : X → Bool) (u v : X → ℕ) (ht : t < n) :
    threshold (stack p u v n) t = binary false p (threshold u t) := by
  funext x
  rw [Bool.eq_iff_iff,threshold,decide_eq_true_eq]
  cases h : p x <;> simp [binary,stack,h,threshold]
  omega

theorem center (p : X → Bool) (hu : ∀ x, u x < n) (v : X → ℕ) :
    threshold (stack p u v n) n = p := by
  funext x
  rw [Bool.eq_iff_iff,threshold,decide_eq_true_eq]
  have := hu x
  cases h : p x <;> simp [stack,h]
  omega

theorem above (p : X → Bool) (hu : ∀ x, u x < n) (v : X → ℕ) (ht : n < t) :
    threshold (stack p u v n) t = binary true p (threshold v (t-n)) := by
  funext x
  rw [Bool.eq_iff_iff,threshold,decide_eq_true_eq]
  have := hu x
  cases h : p x <;> simp [binary,stack,h,threshold] <;> omega

theorem stack_tests (h : Builds (start S) U 0 a) (hp : p ∈ U)
    (hu : ∀ x, u x < n) (hl : Tests U u n b) (hr : Tests U v n b) :
    Tests S (stack p u v n) (n+n) (a+b+1) := by
  intro t ht ht'
  rcases lt_trichotomy t n with htn|rfl|hnt
  · rw [below _ _ _ htn]
    exact prepend h hp _ (hl _ ht htn)
  · rw [center _ hu]
    exact ⟨0,a,le_rfl,by omega,U,h,hp⟩
  · rw [above _ hu _ hnt]
    exact prepend h hp _ (hr _ (by omega) (by omega))

theorem stack_nested (h : Builds (start S) U 0 a) (hp : p ∈ U)
    (hl : Nested U q k b) (hr : Nested U r k b)
    (hf : ∀ x, f x = if p x then r x else q x) :
    Nested S f (k+1) (a+b+1) := by
  obtain ⟨u,hu,rfl,hl⟩ := hl
  obtain ⟨v,hv,rfl,hr⟩ := hr
  unfold Nested
  rw [twice]
  exact ⟨_,stack_lt p hu hv,funext fun x => (hf x).trans (stack_odd _ _ _ _ _).symm,
    stack_tests h hp hu hl hr⟩

theorem encode (h : Budget S f k s) : Nested S f k (s+k) := by
  induction k generalizing S f s with
  | zero =>
    obtain ⟨i,j,hi,hj,hc⟩ := h
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact nested_more (nested_base hc) le_rfl (by omega)
  | succ k ih =>
    obtain ⟨i,j,hi,hj,hc⟩ := h
    cases i with
    | zero => exact nested_more (nested_base hc) (Nat.zero_le _) (by omega)
    | succ i =>
      obtain ⟨T,ht,hf⟩ := hc
      obtain ⟨U,p,a,b,hu,hp,hb,rfl⟩ := ht.first
      obtain ⟨l,r,hl,hr,he⟩ := split_gate hp hb hf
      have hh := Nat.le_of_succ_le_succ hi
      have h' := stack_nested hu hp (ih (hl.relax hh le_rfl)) (ih (hr.relax hh le_rfl)) he
      exact nested_more h' le_rfl (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.NestedCost
