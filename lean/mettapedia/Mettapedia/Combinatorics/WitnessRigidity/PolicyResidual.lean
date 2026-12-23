import Mettapedia.Combinatorics.WitnessRigidity.PolicyProbe

/-!
# Public histories and residual populations

Admissibility refers to the actions. Each must be allowed in every
remaining state. A report that could never arrive yields an empty
population, on which every plan is safe. Thus an impossible report
does not impose a new obligation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent

variable {X Y A O W : Type*} {n : ℕ}

namespace System

variable (M : System X A O W) (s : Set X)

def ready (a : A) := ∀ x ∈ s, M.enabled x a

def after : Set X → List (A × O) → Set X
  | t, [] => t
  | t, (a,o)::h => after (M.post t a o) h

def legal : Set X → List (A × O) → Prop
  | _, [] => True
  | t, (a,o)::h => M.ready t a ∧ legal (M.post t a o) h

theorem after_append (h k : List (A × O)) :
    M.after s (h ++ k) = M.after (M.after s h) k := by
  induction h generalizing s with
  | nil => simp [after]
  | cons p h ih => simp only [List.cons_append,after,ih]

theorem legal_append (h k : List (A × O)) :
    M.legal s (h ++ k) ↔ M.legal s h ∧ M.legal (M.after s h) k := by
  induction h generalizing s with
  | nil => simp [after,legal]
  | cons p h ih => simp only [List.cons_append,after,legal,ih,and_assoc]

end System

namespace Policy

variable {M : System X A O W} {N : System Y A O W} {s : Set X} {t : Set Y}
    {w : W} {h : List (A × O)}

theorem residual (yes : ∀ x, M.accept x w) (tr : transfer M s N t n)
    (len : h.length ≤ n) (ok : M.legal s h) :
    N.legal t h ∧ transfer M (M.after s h) N (N.after t h) (n-h.length) := by
  induction h generalizing n s t with
  | nil => simpa [System.legal,System.after]
  | cons p h ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      rw [System.legal] at ok
      rw [System.legal,System.after,System.after,List.length_cons,Nat.succ_sub_succ_eq_sub]
      have use := (neutral (n := n) yes p.1).mpr ok.1
      obtain ⟨ready,_⟩ := (N.usable_succ ..).mp (action tr _ use)
      obtain ⟨valid,rest⟩ := ih (branch tr use p.2) (Nat.le_of_succ_le_succ len) ok.2
      exact ⟨⟨ready,valid⟩,rest⟩

def refines (M : System X A O W) (s : Set X) (N : System Y A O W) (t : Set Y) (n : ℕ) :=
  ∀ h : List (A × O), h.length ≤ n → M.legal s h →
    (∀ v, (∀ x ∈ M.after s h, M.accept x v) → ∀ y ∈ N.after t h, N.accept y v) ∧
    (h.length < n → ∀ a, M.ready (M.after s h) a → N.ready (N.after t h) a)

theorem of_refines (sim : refines M s N t n) : transfer M s N t n := by
  induction n generalizing s t with
  | zero =>
    intro q ok
    cases q with
    | finish v => exact (sim [] le_rfl trivial).1 v ok
  | succ n ih =>
    rw [succ]
    have root := sim [] (Nat.zero_le _) trivial
    refine ⟨root.1,fun a use => ?_⟩
    have ready := ((M.usable_succ ..).mp use).1
    refine ⟨root.2 (Nat.zero_lt_succ n) a ready,fun o => ih ?_⟩
    intro h len ok
    have ext := sim ((a,o)::h) (Nat.succ_le_succ len) ⟨ready,ok⟩
    exact ⟨ext.1,fun lt => ext.2 (Nat.succ_lt_succ lt)⟩

theorem refines_iff (yes : ∀ x, M.accept x w) :
    transfer M s N t n ↔ refines M s N t n := by
  refine ⟨fun tr h len ok => ?_,of_refines⟩
  have local' := (residual yes tr len ok).2
  refine ⟨finish local',fun lt a ready => ?_⟩
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show n-h.length ≠ 0 by omega)
  rw [e] at local'
  exact ((N.usable_succ ..).mp (action local' a ((neutral yes a).mpr ready))).1

end Policy
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
