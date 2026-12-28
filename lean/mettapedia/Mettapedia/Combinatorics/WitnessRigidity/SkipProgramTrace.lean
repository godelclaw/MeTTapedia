import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramMachine

/-!
# Stable transcripts and exact accounting for terminal padding
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad
open scoped Classical

variable {I Q : Type*}

noncomputable section

variable {M : Machine I Q} {x y : Bits I} {s : Q} {t u b k : ℕ}

theorem next_eq (h : Agrees x y (here M s)) : step M y s = step M x s := by
  cases hh : M.query s with
  | none => simp [step,hh]
  | some i =>
    have he := h i (by simp [here,hh])
    simp [step,hh,he]

theorem trace_eq (h : Agrees x y (read M x s t)) :
    read M y s t = read M x s t ∧ run M y s t = run M x s t := by
  induction t generalizing s with
  | zero => simp [run,read]
  | succ t ih =>
    rw [read] at h
    have hh := next_eq (M := M) (s := s)
      (show Agrees x y (here M s) from fun i hi => h i (mem_union_left _ hi))
    have hg := ih (s := step M x s) (fun i hi => h i (mem_union_right _ hi))
    simp only [run] at hg
    simp only [read,run,Function.iterate_succ_apply,hh,hg.1,hg.2,and_self]

theorem first_time (M : Machine I Q) (x : Bits I) (s : Q) (i : I) (t : ℕ) :
    i ∈ read M x s t ↔ ∃ j < t, M.query (run M x s j) = some i := by
  induction t generalizing s with
  | zero => simp [read]
  | succ t ih =>
    have hh : i ∈ here M s ↔ M.query s = some i := by
      cases h : M.query s <;> simp [here,h,eq_comm]
    rw [read,mem_union,hh,ih]
    constructor
    · rintro (he|⟨j,hj,he⟩)
      · exact ⟨0,Nat.zero_lt_succ _,he⟩
      · exact ⟨j+1,Nat.succ_lt_succ hj,he⟩
    · rintro ⟨_|j,hj,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨j,Nat.lt_of_succ_lt_succ hj,he⟩

theorem stationary (h : accept M s) (x : Bits I) (n : ℕ) :
    run M x s n = s ∧ probes M x s n = 0 := by
  have hh : step M x s = s := by simp [step,h.1]
  refine ⟨Function.iterate_fixed hh n,?_⟩
  induction n with
  | zero => rfl
  | succ n ih => simp [probes,here,h.1,hh,ih]

theorem padded (h : accept M (run M x s t)) (hle : t ≤ u) :
    accept M (run M x s u) ∧ probes M x s u ≤ t ∧
      (read M x s t).card ≤ (read M x s u).card := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨he,hp⟩ := stationary h x n
  rw [split_run,split_probes,split_read,he,hp,Nat.add_zero]
  exact ⟨h,probes_le _ _ _ _,card_le_card subset_union_left⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
