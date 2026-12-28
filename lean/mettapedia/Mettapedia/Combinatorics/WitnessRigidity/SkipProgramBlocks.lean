import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramControl

/-!
# The block sizes count at most the actual number of probes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad
open scoped Classical

variable {I Q : Type*}

noncomputable section

variable {M : Machine I Q} {x y : Bits I} {s : Q} {t u b k : ℕ}
variable {σ : Fin (b+1) → Q} {G : I → I → Prop}

def pieces (M : Machine I Q) (x : Bits I) (b k : ℕ) :=
  segment M k (boundaries M x b k)

theorem read_exists {i : I} (h : i ∈ read M x M.start (b*k)) :
    ∃ j : Fin b, i ∈ (pieces M x b k j).reads x := by
  induction b with
  | zero => simp [read] at h
  | succ b ih =>
    rw [Nat.succ_mul,split_read] at h
    rcases mem_union.mp h with hl|hr
    · obtain ⟨j,hj⟩ := ih hl
      exact ⟨j.castSucc,hj⟩
    · exact ⟨Fin.last b,hr⟩

theorem read_size (M : Machine I Q) (x : Bits I) (b k : ℕ) :
    (∑ j, ((pieces M x b k j).reads x).card) ≤ probes M x M.start (b*k) := by
  induction b with
  | zero => simp [probes]
  | succ b ih =>
    rw [Fin.sum_univ_castSucc,Nat.succ_mul,split_probes]
    exact Nat.add_le_add ih (read_le _ _ _ _)

variable [Fintype I]

theorem multiplicity (M : Machine I Q) (x : Bits I) (b k : ℕ) (i : I) :
    (if i ∈ read M x M.start (b*k) then 1 else 0) +
    (if i ∈ repeated (pieces M x b k) x then 1 else 0) ≤
    (univ.filter fun a => i ∈ (pieces M x b k a).reads x).card := by
  by_cases hh : i ∈ repeated (pieces M x b k) x
  · obtain ⟨a,c,hn,ha,hc⟩ := repeated_iff.mp hh
    have hu : 1 < (univ.filter fun a => i ∈ (pieces M x b k a).reads x).card :=
      one_lt_card.mpr
      ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,c,mem_filter.mpr ⟨mem_univ _,hc⟩,hn⟩
    split_ifs <;> omega
  · rw [ite_eq_right hh,add_zero]
    split
    · next hu =>
      obtain ⟨a,ha⟩ := read_exists hu
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    · exact Nat.zero_le _

theorem repeats_le (M : Machine I Q) (x : Bits I) (b k : ℕ) :
    (read M x M.start (b*k)).card + (repeated (pieces M x b k) x).card ≤
      probes M x M.start (b*k) := by
  have hh := sum_le_sum (s := univ) (fun i _ => multiplicity M x b k i)
  rw [sum_add_distrib,← double_count (fun j => (pieces M x b k j).reads x) univ
    (fun _ => subset_univ _)] at hh
  simpa using hh.trans (read_size M x b k)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipProgram
