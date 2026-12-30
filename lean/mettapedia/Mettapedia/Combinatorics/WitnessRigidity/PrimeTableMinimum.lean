import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryPull
import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableSharp

/-!
# Minimum read-once size and the strict projection inequality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I J Q : Type} [Fintype I] [Fintype J] {m n b : ℕ} {f : Test I} {g : Test J}

def Admits (f : Test I) (n : ℕ) :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Machine I Q), Free M ∧ Wins M = f ∧ Fintype.card Q = n

structure Minimum (f : Test I) (n : ℕ) : Prop where
  admits : Admits f n
  least : ∀ k, Admits f k → n ≤ k

omit [Fintype I] in
theorem Minimum.pos (h : Minimum f n) : 0 < n := by
  obtain ⟨Q,_,M,_,_,rfl⟩ := h.admits
  have : Nonempty Q := ⟨M.start⟩
  exact Fintype.card_pos

omit [Fintype I] in
theorem admits_minimum (h : Admits f n) : ∃ k, Minimum f k ∧ k ≤ n := by
  have he : ∃ k, Admits f k := ⟨n,h⟩
  exact ⟨Nat.find he,⟨Nat.find_spec he,fun k hk => Nat.find_min' he hk⟩,Nat.find_min' he h⟩

theorem Admits.project (p : Wiring I J) (h : Admits g n) (hb : (Replication.aliases p univ).card ≤ b) :
    ∃ k, Admits (ResidualMemory.project p g) k ∧ k ≤ (n-1)*2^b+1 := by
  obtain ⟨Q,_,M,hf,rfl,rfl⟩ := h
  obtain ⟨S,P,hp,he,hk⟩ := ResidualMemory.transfer hf p hb
  exact ⟨_,⟨S,inferInstance,P,hp,he,rfl⟩,hk⟩

theorem strict (p : Wiring I J) (hg : Minimum g n)
    (hf : Minimum (ResidualMemory.project p g) m)
    (he : (Replication.aliases p univ).card ≤ b) (hb : 0 < b) :
    (m:ℚ) / n < 2^b := by
  obtain ⟨k,hk,h⟩ := hg.admits.project p he
  have hh : m ≤ (n-1)*2^b+1 := (hf.least k hk).trans h
  have hx : 1 < 2^b := one_lt_pow₀ (by decide : (1:ℕ) < 2) hb.ne'
  have hn := hg.pos
  have hu : m < 2^b*n := by
    conv_rhs => rw [mul_comm,← Nat.sub_add_cancel (show 1 ≤ n from hn),add_mul,one_mul]
    omega
  rw [div_lt_iff₀ (by exact_mod_cast hn)]
  exact_mod_cast hu

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
