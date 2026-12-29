import Mettapedia.Combinatorics.WitnessRigidity.ProbeHalt
import Mettapedia.Combinatorics.WitnessRigidity.ReplicationSites

/-!
# The retested variables of a finite history
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I J K : Type*} {p : Wiring I J} {q : Wiring J K}
variable {h l : List I} {i : I} {j : J}

/-- Exactly the second and later occurrences appear in this set, once per site. -/
def reused (l : List I) := l.toFinset.filter fun i => 2 ≤ l.count i

theorem mem_reused : i ∈ reused l ↔ 2 ≤ l.count i := by
  simp only [reused,mem_filter,List.mem_toFinset]
  exact ⟨And.right,fun h => ⟨List.count_pos_iff.mp (by omega),h⟩⟩

theorem reused_cons (p : I) (l : List I) :
    i ∈ reused (p :: l) ↔ (i = p ∧ i ∈ l) ∨ i ∈ reused l := by
  rw [mem_reused,mem_reused]
  by_cases he : i = p
  · subst p
    simp only [List.count_cons_self,← List.count_pos_iff, true_and]
    omega
  · simp [Ne.symm he,he]

theorem reused_append (l h : List I) :
    reused (l ++ h) = reused l ∪ reused h ∪ (l.toFinset ∩ h.toFinset) := by
  ext i
  simp only [mem_union,mem_inter,mem_reused,List.count_append,List.mem_toFinset,
    ← List.count_pos_iff]
  omega

variable {Q : Type*} {M : Machine I Q} {x : Bits I} {s z : Q} {t : ℕ}

theorem retested_cons [Fintype I] (hp : M.query s = some i) (j : I) :
    j ∈ retested M x s (t+1) ↔
      (j = i ∧ j ∈ SkipProgram.read M x (M.next s (x i)) t) ∨
      j ∈ retested M x (M.next s (x i)) t := by
  have he (u) : run M x s (u+1) = run M x (M.next s (x i)) u := by
    simp [run,Function.iterate_succ_apply,step,hp]
  rw [mem_retested,mem_retested,first_time]
  constructor
  · rintro ⟨u,_|v,hu,hv,hu',hv'⟩
    · omega
    rw [he] at hv'
    cases u with
    | zero =>
      change M.query s = some j at hu'
      exact Or.inl ⟨Option.some.inj (hu'.symm.trans hp),v,by omega,hv'⟩
    | succ u =>
      rw [he] at hu'
      exact Or.inr ⟨u,v,by omega,by omega,hu',hv'⟩
  · rintro (⟨rfl,v,hv,hv'⟩|⟨u,v,hu,hv,hu',hv'⟩)
    · exact ⟨0,v+1,by omega,by omega,hp,by rw [he,hv']⟩
    · exact ⟨u+1,v+1,by omega,by omega,by rw [he,hu'],by rw [he,hv']⟩

theorem retested_halt [Fintype I] (hh : Halt M x s l z) :
    retested M x s l.length = reused l := by
  induction hh with
  | stop => ext; simp [mem_retested,mem_reused]
  | ask hp h ih =>
    ext j
    rw [List.length_cons,retested_cons hp,reused_cons,ih,h.runs.2,List.mem_toFinset]

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
