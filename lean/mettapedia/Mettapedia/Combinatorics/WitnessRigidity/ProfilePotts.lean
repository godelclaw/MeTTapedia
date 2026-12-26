import Mettapedia.Combinatorics.WitnessRigidity.ProfileCluster

/-!
# An explicit finite Potts bound

Adjoin one edge at a time. The part from disconnected endpoints
adds at most one third of the old count. The probability of connected
endpoints is bounded uniformly in the choice of the preceding edges.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open DynamicCover Finset
open scoped Classical

noncomputable def factor (t : ℕ) : ℝ := 4/3 + 3 * (4/5)^t

theorem factor_pos (t : ℕ) : 0 < factor t := by unfold factor; positivity

namespace Tree
variable {R : Type*} [Fintype R] {n t : ℕ} (T : Tree R n)

theorem insert_bound (le : 2*t ≤ n) {s : Finset (Edge R)} {b : Edge R} (absent : b ∉ s) :
    (T.Z (insert b s) : ℝ) ≤ factor t * T.Z s := by
  let p := fun z => T.Legal s z ∧ T.Mono z b
  let q := fun z => T.Reach z (T.base b false) (T.base b true)
  let c := hits (fun z => p z ∧ q z)
  let d := hits (fun z => p z ∧ ¬q z)
  have old : (T.Z (insert b s) : ℝ) ≤ (T.Z s : ℝ) + ((c : ℝ) + d) := by
    have h : T.Z (insert b s) ≤ T.Z s + hits p := T.insert_le b
    rw [hits_split p q] at h
    exact_mod_cast h
  have off : 3 * (d : ℝ) ≤ T.Z s := by exact_mod_cast T.unconnected s b
  have cl : 5^t * c ≤ 3 * 4^t * T.Z s := by
    apply le_trans _ (T.cluster_bound s absent le)
    exact Nat.mul_le_mul_left _ (hits_sub (fun z h => ⟨h.1.1, h.2⟩))
  have on : (c : ℝ) ≤ 3 * (4/5 : ℝ)^t * T.Z s := by
    rw [div_pow]
    field_simp
    rw [Nat.mul_comm (5^_) _] at cl
    exact_mod_cast cl
  unfold factor
  linarith only [old, off, on]

theorem partition_bound (le : 2*t ≤ n) (s : Finset (Edge R)) :
    (T.Z s : ℝ) ≤ 3 ^ Fintype.card (Root R) * factor t ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simpa using (show (T.Z ∅ : ℝ) ≤ 3 ^ Fintype.card (Root R) by exact_mod_cast T.Z_empty)
  | @insert b s absent ih =>
    apply (T.insert_bound le absent).trans
    rw [card_insert_of_notMem absent, pow_succ, ← mul_assoc, mul_comm (factor t)]
    exact mul_le_mul_of_nonneg_right ih (factor_pos t).le

theorem column_bound (le : 2*t ≤ n) :
    (hits (Proper T.adj) : ℝ) ≤
      3 ^ Fintype.card (Root R) * factor t ^ Fintype.card (Edge R) := by
  apply (Nat.cast_le.mpr T.columns_le).trans
  exact T.partition_bound le univ

end Tree
end Mettapedia.Combinatorics.WitnessRigidity.Profile
