import Mettapedia.Combinatorics.WitnessRigidity.TritFrame

/-!
# Recognizing unused slots

An equality between two halves of a truth table certifies invariance
under a sign reversal. For a table on as many independent coordinates
as active signs, no such equality can succeed.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

namespace Packed

variable {ι : Type*} [DecidableEq ι] {i j : ι} {x : Finset ι}
variable {a b k n r t : ℕ} {u v : Frame ι} {f g : Finset ι → F} {p q : Mask} {S T : Finset ι}
variable {A : ι → ι → F} {e : F}

def ignoresLane (u a : ℕ) : Bool :=
  ((u ^^^ (u >>> (9*(1 <<< a)))) &&& (axis a).pos) == 0

def Mask.ignores (p : Mask) (a : ℕ) : Bool := ignoresLane p.pos a && ignoresLane p.neg a

theorem flip_bound (ha : a < 8) (hk : k < 2^8) : k ^^^ 2^a < 2^8 :=
  Nat.xor_lt_two_pow hk (Nat.pow_lt_pow_right (by decide) ha)

theorem flip_add (ha : a < 8) (hk : k < 2^8) (h : k.testBit a = false) :
    k ^^^ 2^a = 2^a + k := by
  have b : ∀ a : Fin 8, ∀ k : Fin 256, k.val.testBit a.val = false →
      k.val ^^^ 2^a.val = 2^a.val + k.val := by decide +kernel
  exact b ⟨a,ha⟩ ⟨k,hk⟩ h

theorem ignoresLane_low {u : ℕ} (h : ignoresLane u a = true) (ha : a < 8)
    (hk : k < 2^8) (b : k.testBit a = false) :
    u.testBit (9*k) = u.testBit (9*(k ^^^ 2^a)) := by
  have a₀ := (axis_at ha hk).1
  simp [signAt,b] at a₀
  have e := congrArg (fun z : ℕ => z.testBit (9*k)) (beq_iff_eq.mp h)
  rw [flip_add ha hk b,Nat.mul_add]
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,a₀,
    Bool.and_true,Nat.zero_testBit,Nat.shiftLeft_eq,one_mul] at e
  simpa using e

theorem ignoresLane_flip {u : ℕ} (h : ignoresLane u a = true) (ha : a < 8)
    (hk : k < 2^8) : u.testBit (9*k) = u.testBit (9*(k ^^^ 2^a)) := by
  cases b : k.testBit a
  · exact ignoresLane_low h ha hk b
  have e := ignoresLane_low h ha (flip_bound ha hk)
    (by rw [Nat.testBit_xor,Nat.testBit_two_pow,b]; simp)
  simpa [Nat.xor_assoc] using e.symm

theorem At.ignores (h : At p k e) (hp : p.ignores a = true) (ha : a < 8)
    (hk : k < 2^8) : At p (k ^^^ 2^a) e := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hp
  rw [At,← ignoresLane_flip hl ha hk,← ignoresLane_flip hr ha hk]
  exact h

theorem Sees.flip (h : Sees v n k x) (d : Distinct v n) (ha : a < n) :
    Sees v n (k ^^^ 2^a) (turn (v.col a) x) := by
  intro b hb
  by_cases e : b = a
  · subst b
    rw [Frame.val_turn,← h a ha]
    simp only [signAt,Nat.testBit_xor,Nat.testBit_two_pow]
    cases k.testBit a <;> simp
  rw [Frame.val_other (fun he => e (d b hb a ha he)),← h b hb]
  simp [signAt,Nat.testBit_xor,Ne.symm e]

theorem Reads.unused (h : Reads v n p f) (hn : n ≤ 8) (d : Distinct v n)
    (ha : a < n) (u : p.ignores a = true) (x : Finset ι) :
    f x = f (turn (v.col a) x) := by
  obtain ⟨k,hk,hx⟩ := realize v x 8
  have e := hx.mono hn
  have b := ha.trans_le hn
  exact ((h x k hk e).ignores u b hk).unique (h _ _ (flip_bound b hk) (e.flip d ha))

def slots (v : Frame ι) (n : ℕ) := (range n).image v.col

theorem mem_slots : i ∈ slots v n ↔ ∃ a < n, v.col a = i := by
  simp [slots]

theorem col_mem (v : Frame ι) (ha : a < n) : v.col a ∈ slots v n :=
  mem_slots.mpr ⟨a,ha,rfl⟩

theorem exact_slots (h : S ⊆ slots v n) (e : S.card = n) :
    slots v n = S ∧ Distinct v n := by
  have le : (slots v n).card ≤ S.card := by
    rw [e]
    exact card_image_le.trans (card_range _).le
  have eq := (eq_of_subset_of_card_le h le).symm
  have inj := (card_image_iff (s := range n) (f := v.col)).mp
    (by change (slots v n).card = _; rw [eq,e,card_range])
  exact ⟨eq,fun _ ha _ hb => inj (mem_range.mpr ha) (mem_range.mpr hb)⟩

variable [Fintype ι]

theorem active_changes (q : Quadratic f A) (hi : i ∈ vertices A)
    (e : ∀ x, f x = f (turn i x)) : False := by
  have z (x) : linear (A i) x = 0 := by
    have d := q.diff i x
    rw [e x,sub_self] at d
    exact (mul_eq_zero.mp d.symm).resolve_left (spin_ne i x)
  obtain ⟨j,hj⟩ := mem_vertices.mp hi
  exact hj ((linear_zero_iff _).mp z j)

end Packed

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
