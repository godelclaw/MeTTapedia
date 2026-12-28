import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramTrace
import Mettapedia.Combinatorics.WitnessRigidity.ProbeProjectionLoss

/-!
# Halting histories without terminal padding
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
open Finset CrossRead SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {x : Bits I}
variable {s z : Q} {l : List I} {r t : ℕ}

/-- A finite path up to its first terminal. The last state is observable. -/
inductive Halt (M : Machine I Q) (x : Bits I) : Q → List I → Q → Prop
  | stop {s : Q} : M.query s = none → Halt M x s [] s
  | ask {s : Q} {i : I} {l : List I} {z : Q} : M.query s = some i →
      Halt M x (M.next s (x i)) l z → Halt M x s (i :: l) z

theorem Halt.terminal (h : Halt M x s l z) : M.query z = none := by
  induction h with
  | stop he => exact he
  | ask _ _ ih => exact ih

theorem Halt.runs (h : Halt M x s l z) :
    run M x s l.length = z ∧ SkipProgram.read M x s l.length = l.toFinset := by
  induction h with
  | stop => simp [run, SkipProgram.read]
  | ask he _ ih =>
    rw [List.length_cons, SkipProgram.read]
    simp only [run] at ih
    simp [run, Function.iterate_succ_apply, step, he, here, ih]

theorem Halt.unique {l' : List I} {z' : Q} (h : Halt M x s l z) (h' : Halt M x s l' z') :
    l = l' ∧ z = z' := by
  induction h generalizing l' z' with
  | stop he =>
    cases h' with
    | stop => simp
    | ask he' => simp [he] at he'
  | ask he _ ih =>
    cases h' with
    | stop he' => simp [he] at he'
    | ask he' h' =>
      obtain rfl := Option.some.inj (he.symm.trans he')
      obtain ⟨rfl,rfl⟩ := ih h'
      exact ⟨rfl,rfl⟩

theorem reached (h : M.query (run M x s t) = none) :
    ∃ l, Halt M x s l (run M x s t) ∧
      SkipProgram.read M x s t = l.toFinset ∧ probes M x s t = l.length := by
  induction t generalizing s with
  | zero => exact ⟨[],.stop h,by simp [SkipProgram.read],rfl⟩
  | succ t ih =>
    have en : run M x s (t+1) = run M x (step M x s) t := Function.iterate_succ_apply ..
    rw [en] at h ⊢
    obtain ⟨l,hl,hr,hp⟩ := ih h
    cases hs : M.query s with
    | none =>
      have he : step M x s = s := by simp [step,hs]
      rw [he] at hl hr hp ⊢
      exact ⟨l,hl,by simp [SkipProgram.read,here,hs,he,hr],by simp [probes,here,hs,he,hp]⟩
    | some i =>
      have he : step M x s = M.next s (x i) := by simp [step,hs]
      rw [he] at hl hr hp ⊢
      exact ⟨i::l,.ask hs hl,by simp [SkipProgram.read,here,hs,he,hr],
        by simp [probes,here,hs,he,hp,Nat.add_comm]⟩

def Within (M : Machine I Q) (x : Bits I) (s : Q) (r : ℕ) :=
  ∃ t, accept M (run M x s t) ∧ t ≤ (SkipProgram.read M x s t).card + r

theorem within_iff :
    Within M x s r ↔ ∃ l z, Halt M x s l z ∧ M.final z ∧ Wiring.repeats l ≤ r := by
  constructor
  · rintro ⟨t,⟨he,hf⟩,ht⟩
    obtain ⟨l,hl,hr,hp⟩ := reached he
    refine ⟨l,_,hl,hf,?_⟩
    rw [hr] at ht
    have := probes_le M x s t
    unfold Wiring.repeats
    omega
  · rintro ⟨l,z,hl,hf,hr⟩
    obtain ⟨he,hd⟩ := hl.runs
    refine ⟨l.length,?_,?_⟩
    · rw [he]
      exact ⟨hl.terminal,hf⟩
    · rw [hd]
      unfold Wiring.repeats at hr
      omega


end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
