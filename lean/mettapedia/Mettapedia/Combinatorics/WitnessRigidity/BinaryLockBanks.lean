import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockPath

/-!
# Optimal representation loss and expensive continuations at a single state
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad RereadGap SkipProgram ProbeProjection ResidualMemory
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I J Q A K : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {p : Wiring I J} {M : Machine J Q} {out : Q → K}
variable {ok : Bits I → K → Prop} {yes : K → Prop} {l b h : ℕ}

variable [Fintype J]

theorem Solves.cost (hs : Solves G p M) (hg : ResidualMemory.Hard G side l)
    (hb : (Replication.aliases p univ).card ≤ b) :
    2^(3*l+1) ≤ (Fintype.card (bank M)-1)*2^b := by
  obtain ⟨S,P,hf,he,hu⟩ := ResidualMemory.pull M p hb
  have ha (x) (hx : Legal G x) : Wins P x := by rw [he]; exact hs.1 x hx
  have hn (x) (hx : Wins P x) : Allowed G x := by rw [he] at hx; exact hs.2 x hx
  exact Nat.le_of_lt_succ ((hg.free ha hn hf).trans_le hu)

theorem Solves.free [Fintype Q] (hs : Solves G p M) (hg : ResidualMemory.Hard G side l)
    (hb : (Replication.aliases p univ).card ≤ b) (hf : Free M) :
    2^(3*l+1) ≤ (Fintype.card Q-1)*2^b :=
  (hs.cost hg hb).trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hf.count _))

variable [Fintype A]

theorem Solves.record (hs : Solves G p M) (hg : ResidualMemory.Hard G side l)
    (hb : (Replication.aliases p univ).card ≤ b) (r : Bits J → ℕ → A) :
    2^(3*l+1) ≤ (∑ a, (atLabel M r a).card) * 2^b :=
  (hs.cost hg hb).trans (Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.mpr (bank_bound M r)))

theorem Solves.hub (hs : Solves G p M) (hg : ResidualMemory.Hard G side l)
    (hb : (Replication.aliases p univ).card ≤ b) (r : Bits J → ℕ → A)
    (hn : Fintype.card A * 2^b ≤ 2^l) :
    ∃ a, 2^(2*l) < (atLabel M r a).card := by
  by_contra! hsmall
  have ht : ∑ a, (atLabel M r a).card ≤ Fintype.card A * 2^(2*l) :=
    by simpa using sum_le_sum (s := (univ : Finset A)) fun a _ => hsmall a
  have hu := (hs.record hg hb r).trans (Nat.mul_le_mul_right _ ht)
  rw [mul_right_comm] at hu
  have hh := hu.trans (Nat.mul_le_mul_right _ hn)
  rw [← pow_add] at hh
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show l+2*l < 3*l+1 by omega)).not_ge hh

theorem Solves.live {r : Bits J → ℕ → A} (hs : Solves G p M)
    (hg : ResidualMemory.Hard G side l) (hb : (Replication.aliases p univ).card ≤ b)
    (hr : Online M r) (hn : Fintype.card A * 2^b ≤ 2^l) :
    ∃ a, 2^(2*l) < (atLabel M r a).card ∧ l < (ResidualMemory.live M r a).card := by
  obtain ⟨a,he⟩ := hs.hub hg hb r hn
  refine ⟨a,he,?_⟩
  by_contra! hsmall
  apply he.not_ge
  rw [pow_mul]
  exact (hr.local_bound a).trans ((Nat.pow_le_pow_right (by decide : 0 < 3) hsmall).trans
    (Nat.pow_le_pow_left (by decide) _))

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
