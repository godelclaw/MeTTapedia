import Mettapedia.Combinatorics.WitnessRigidity.GapCompletion
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingSource

/-!
# Counting the coupled score in undirected conflicts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct CrossRead SkipLaw SkipTrace SkipSparse SkipLoad ConflictHybrid
open scoped Classical BigOperators

noncomputable section

variable {I J C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}
variable {x z : Bits I} {w : Word I} {owner : I → J}

/-- Three eighths of the number of vertices in undirected conflicts. -/
def Allowed (G : I → I → Prop) (x : Bits I) :=
  4 * (RereadGap.conflicts G x).card ≤ 3 * Fintype.card I

theorem score_eq (hs : ∀ i j, G i j → G j i) (ha : Across G side) (x : Bits I) :
    2 * score G side x = ((RereadGap.conflicts G x).card : ℝ) := by
  let T := univ.filter (fun i => x i = true)
  let W := (right side).filter (fun i => x i = true)
  have he : RereadGap.conflicts G x = between G T T := by
    ext p
    simp [T,RereadGap.conflicts]
  have hw : between G T W = ConflictHybrid.inside G side T := by
    ext p
    simp only [W,T,mem_between,ConflictHybrid.inside,mem_filter,mem_forward,mem_univ,mem_right]
    constructor
    · rintro ⟨hg,hi,hj,hk⟩
      exact ⟨⟨hg,across_left ha hj (hs _ _ hg),hj⟩,hi,trivial,hk⟩
    rintro ⟨⟨hg,_,hh⟩,hi,_,hk⟩
    exact ⟨hg,hi,hh,hk⟩
  have hh : score G side x = (countTo G W T : ℝ) := by
    rw [score,from_vertex,Nat.cast_sum]
    simp only [hit,ite_mul,one_mul,zero_mul,← sum_filter]
    refine sum_congr rfl fun i _ => ?_
    have h : (nb G i).filter (fun j => x j = true) = T.filter (G i) := by
      ext j; simp [T,and_comm]
    rw [← h]
    have ht := sum_filter (fun j => x j = true) (fun _ => (1:ℝ)) (s := nb G i)
    rw [sum_const,nsmul_eq_mul,mul_one] at ht
    exact (sum_congr rfl fun j _ => by by_cases h : x j = true <;> simp [h]).trans ht.symm
  rw [hh,SkipSparse.reverse hs,countTo,hw,he]
  exact_mod_cast ConflictHybrid.internal hs ha T

theorem Allowed.score_le (h : Allowed G x) (hs : ∀ i j, G i j → G j i) (ha : Across G side) :
    score G side x ≤ 3/8 * (Fintype.card I : ℝ) := by
  have ht : 4*((RereadGap.conflicts G x).card : ℝ) ≤ 3*Fintype.card I := by
    unfold Allowed at h;exact_mod_cast h
  linarith only [ht,score_eq hs ha x]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
