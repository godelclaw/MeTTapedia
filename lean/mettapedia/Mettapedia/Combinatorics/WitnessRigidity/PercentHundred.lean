import Mettapedia.Combinatorics.WitnessRigidity.PercentHosts

/-!
# A fixed exponential base for the one-percent budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram SkipHosts
open scoped Classical

noncomputable section

theorem linear_rate {n D q : ℕ} (hd : 0 < D) (hn : D ≤ n) (hq : 2^(n / D) < q) :
    2^n < q^(2*D) := by
  let k := n / D
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have hh : n < (k+1)*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  have hc : n ≤ k*(2*D) :=
    hh.le.trans ((Nat.mul_le_mul_right D (show k+1 ≤ 2*k by omega)).trans_eq (by ring))
  calc
    2^n ≤ 2^(k*(2*D)) := Nat.pow_le_pow_right (by decide) hc
    _ = (2^k)^(2*D) := pow_mul _ _ _
    _ < q^(2*D) := Nat.pow_lt_pow_left hq (by positivity)

/-- The integer form of a bound with exponent c n, where c = 1/E and n = 2m.
The same graph works for all programs and all admissible positive paths. -/
theorem hundred :
    ∃ E : ℕ, 0 < E ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Vertex (Fin m) → Vertex (Fin m) → Prop,
        (∀ i, ¬ G i i) ∧ (∀ i j, G i j → G j i) ∧ Across G color ∧
        (∀ i, (nb G i).card ≤ 100) ∧
        ∀ (Q : Type) [Fintype Q] (M : Machine (Vertex (Fin m)) Q), SoundRun G M →
          AcceptsWithin G M ((m+m) / 100) → 2^(m+m) < (Fintype.card Q)^E := by
  obtain ⟨D,hd,m₀,hm₀⟩ := PercentRead.all_large
  refine ⟨2*D,by positivity,m₀+D,?_⟩
  intro m hm
  obtain ⟨G,hs,hb,hg,hh⟩ := hm₀ m (by omega)
  refine ⟨G,fun i h => hb i i h rfl,hs,hb,hg,?_⟩
  intro Q _ M hM ha
  have hh' := hh Q M hM
  rw [show Fintype.card (Vertex (Fin m)) = m+m by simp [Vertex]] at hh'
  apply linear_rate hd (by omega)
  apply hh'
  intro x hx
  obtain ⟨t,ht,hr⟩ := ha x hx
  exact ⟨t,ht,by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
