import Mettapedia.Combinatorics.WitnessRigidity.RowRank
import Mettapedia.Combinatorics.WitnessRigidity.Spectrum

/-!
# Independent products of affine systems

Block sums preserve row independence and multiply support counts. This
lets one pad checks without introducing dependencies or hidden variables.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J κ L : Type*} [Fintype ι] [Fintype J] [Fintype κ] [Fintype L]
  {a : J → ι → F} {b : J → F} {c : L → κ → F} {d : L → F}

def blocks (a : J → ι → F) (c : L → κ → F) : J ⊕ L → ι ⊕ κ → F
  | .inl j => Sum.elim (a j) (fun _ => 0)
  | .inr l => Sum.elim (fun _ => 0) (c l)

omit [Fintype ι] [Fintype κ] in
theorem blocks_independent (ha : LinearIndependent F a) (hc : LinearIndependent F c) :
    LinearIndependent F (blocks a c) := by
  rw [Fintype.linearIndependent_iff] at ha hc ⊢
  intro g h
  rw [Fintype.sum_sum_type] at h
  rw [Sum.forall]
  constructor
  · apply ha (fun i => g (.inl i))
    ext i
    simpa [sum_apply,blocks] using congrFun h (.inl i)
  · apply hc (fun i => g (.inr i))
    ext i
    simpa [sum_apply,blocks] using congrFun h (.inr i)

omit [Fintype ι] [Fintype κ] in
theorem blocks_truth (x : Finset ι) (y : Finset κ) :
    system (blocks a c) (Sum.elim b d) (x.disjSum y) ≠ 0 ↔
      system a b x ≠ 0 ∧ system c d y ≠ 0 := by
  rw [system_truth,Sum.forall,system_truth,system_truth]
  simp [sum_disjSum,blocks]

theorem blocks_weight (a : J → ι → F) (b : J → F) (c : L → κ → F) (d : L → F) :
    weight (system (blocks a c) (Sum.elim b d)) = weight (system a b) * weight (system c d) := by
  unfold weight
  rw [← card_product]
  symm
  let e := (sumEquiv (α := ι) (β := κ)).symm.toEquiv
  apply card_bij' (fun s _ => e s) (fun t _ => e.symm t)
  · rintro ⟨x,y⟩ h
    simpa [e,blocks_truth] using h
  · intro t h
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective t
    rw [e.symm_apply_apply]
    simpa [e,blocks_truth] using h
  · exact fun _ _ => e.symm_apply_apply _
  · exact fun _ _ => e.apply_symm_apply _

/-- Attainability for fixed ambient size and full row rank. -/
def RankWeight (n r w : ℕ) : Prop :=
  ∃ (I K : Type) (_ : Fintype I) (_ : Fintype K) (A : K → I → F) (B : K → F),
    Fintype.card I = n ∧ Fintype.card K = r ∧ LinearIndependent F A ∧ weight (system A B) = w

variable {n m r s w v : ℕ}

theorem RankWeight.mul (h : RankWeight n r w) (k : RankWeight m s v) :
    RankWeight (n+m) (r+s) (w*v) := by
  obtain ⟨I,K,hI,hK,A,B,rfl,rfl,ha,rfl⟩ := h
  obtain ⟨I',K',hI',hK',C,D,rfl,rfl,hc,rfl⟩ := k
  exact ⟨_,_,inferInstance,inferInstance,blocks A C,Sum.elim B D,
    Fintype.card_sum,Fintype.card_sum,blocks_independent ha hc,blocks_weight A B C D⟩

theorem RankWeight.free (n : ℕ) : RankWeight n 0 (2^n) := by
  refine ⟨Fin n,Fin 0,inferInstance,inferInstance,fun _ _ => 0,fun _ => 0,
    Fintype.card_fin _,Fintype.card_fin _,?_,?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact Fin.elim0 i
  · simp [system_weight]

theorem RankWeight.check (hn : 0 < n) (b : F) :
    RankWeight n 1 (weight (modCheck n b)) := by
  refine ⟨Fin n,Unit,inferInstance,inferInstance,fun _ _ => 1,fun _ => b,
    Fintype.card_fin _,by simp,?_,rfl⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  simpa using congrFun hc (⟨0,hn⟩ : Fin n)

theorem RankWeight.pow (h : RankWeight n r w) (k : ℕ) :
    RankWeight (n*k) (r*k) (w^k) := by
  induction k with
  | zero => simpa using RankWeight.free 0
  | succ k ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

theorem RankWeight.pin (k : ℕ) : RankWeight k k 1 := by
  have he : RankWeight 1 1 1 := by
    have := RankWeight.check (by decide : 0 < 1) 0
    rw [modCheck_weight] at this
    exact (by convert this using 1; decide)
  simpa using he.pow k

theorem RankWeight.pairs (k : ℕ) : RankWeight (2*k) k 1 := by
  have he : RankWeight 2 1 1 := by
    have := RankWeight.check (by decide : 0 < 2) 0
    rw [modCheck_weight] at this
    change RankWeight 2 1 (hit 2).card at this
    rwa [hit_two] at this
  simpa using he.pow k

theorem RankWeight.compact (hr : r ≤ n) (hn : n ≤ 2*r) : RankWeight n r 1 := by
  have h := (RankWeight.pairs (n-r)).mul (RankWeight.pin (2*r-n))
  rwa [show 2*(n-r)+(2*r-n) = n by omega,show n-r+(2*r-n) = r by omega,one_mul] at h

theorem RankWeight.pad_check (hr : 0 < r) {k : ℕ} (hk : 0 < k) (hle : k ≤ m+2) (a : F) :
    RankWeight (2*r+m) r (weight (modCheck k a) * 2^(m+2-k)) := by
  have h := ((RankWeight.check hk a).mul (RankWeight.pairs (r-1))).mul
    (RankWeight.free (m+2-k))
  rwa [show k+2*(r-1)+(m+2-k) = 2*r+m by omega,show 1+(r-1)+0 = r by omega,mul_one] at h

end Mettapedia.Combinatorics.WitnessRigidity
