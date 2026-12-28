import Mettapedia.Combinatorics.WitnessRigidity.PrefixBank

/-!
# Explicit simultaneous families of polynomial cardinality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula.Scale
open Finset CrossRead ProbeProjection ProbeProjection.Rows LabelCover Isolation SkipProgram SkipLaw SkipHosts SkipTrace
open scoped Classical

noncomputable section

variable {v n t k : ℕ}

theorem ceil_bound {x : ℕ} (hx : 1 < x) : 2^Nat.clog 2 x < 2*x := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hx
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hx
  calc
    _ = 2^(Nat.clog 2 x).pred * 2 := by
      rw [← pow_succ]
      congr 1
      exact (Nat.succ_pred_eq_of_pos hp).symm
    _ < _ := by omega

def subdim (k v : ℕ) := Nat.clog 2 (2 * (k * 2^labels v * (2^labels v - 1)))
def family (k v : ℕ) := LabelCover.count k (2 ^ subdim k v)

theorem family_bound (hk : 0 < k) (hv : 0 < v) :
    family k v ≤ 1280000 * k^2 * v^2 + 8 := by
  have hq : 2^labels v < 200*v := by
    have := ceil_bound (by omega : 1 < 100*v)
    unfold labels
    omega
  have hq' : 100*v ≤ 2^labels v := Nat.le_pow_clog (by decide) _
  have hn : 0 < 2^labels v - 1 := by omega
  have hc : 0 < k * 2^labels v * (2^labels v - 1) := by positivity
  have hh := ceil_bound (by omega : 1 < 2*(k*2^labels v*(2^labels v-1)))
  have hj : 2 ^ subdim k v ≤ 2 * (2 * (k * (200*v) * (200*v))) := by
    apply hh.le.trans
    have hq'' : 2^labels v - 1 ≤ 200*v := by omega
    gcongr
  unfold family LabelCover.count
  calc
    _ ≤ 8 * (2 * (2 * (k * (200*v) * (200*v))) * k + 1) := by gcongr
    _ = _ := by ring

theorem dimension {d : ℕ} (hv : 0 < v) (ht : 13 + 9*d ≤ labels v)
    (hk : k ≤ (2 * length v (labels v ^ 2)) ^ d) :
    subdim k v ≤ labels v ^ 2 := by
  let l := labels v
  have hh : 4 ≤ l^2 := by unfold l; nlinarith
  have hb : 2 * length v (l^2) ≤ 2^(l*9) := by
    have he := exp_bound hv hh (show 13 ≤ labels v by omega) le_rfl
    calc
      _ ≤ 2^l * 2^(l*8) := Nat.mul_le_mul (by
        have := Nat.le_mul_of_pos_left v (by decide : 0 < 100)
        have h : 100*v ≤ 2^l := Nat.le_pow_clog (by decide) _
        omega) he
      _ = _ := by rw [← pow_add]; congr 1; omega
  have he := hk.trans (Nat.pow_le_pow_left hb d)
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ 2 * ((2^(l*9))^d * 2^l * 2^l) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ he) (Nat.sub_le _ _))
    _ = 2^((l*9*d+l+l)+1) := by rw [← pow_mul,← pow_add,← pow_add,pow_succ];ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold l; nlinarith)

theorem bank_shrink {I K J A R : Type*} [Fintype I] [Fintype K] [Fintype J] [Fintype R]
    {D b : ℕ} {e : Tag (Fin n) ↪ Bits R}
    {p : A → Wiring I (Address b R)} (hp : Bank D I A K e p)
    (hc : Fintype.card J ≤ Fintype.card K) : Bank D I A J e p := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_⟩
  intro F
  obtain ⟨u,hu⟩ := hp.2.2.2 (Function.extend f F (fun _ => ∅))
  refine ⟨u,?_⟩
  intro Q _ M out hs
  apply hu Q M (f ∘ out)
  intro x
  obtain ⟨l,z,h,hz,hr⟩ := hs x
  exact ⟨l,z,h,by simpa only [Success,Function.comp_apply,f.injective.extend_apply] using hz,hr⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula.Scale
