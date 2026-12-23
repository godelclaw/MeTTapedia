import Mettapedia.Combinatorics.WitnessRigidity.ControllerOrbit
import Mathlib.Data.Nat.ModEq

/-!
# An exact clock and memory criterion for finite action traces

A free clock has p phases and the controller has r internal states per
phase. Flatten the product by taking the remainder modulo p as the
phase. An instruction can choose the next internal state freely, while
the phase must advance by one.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Controller

open Finset Function
variable {A : Type*} {p r L P : ℕ}

structure Clock (p r : ℕ) (A : Type*) where
  start : Fin (p*r)
  phase : start.val % p = 0
  next : Fin (p*r) → Fin (p*r)
  tick : ∀ i, (next i).val % p = (i.val+1) % p
  out : Fin (p*r) → A

namespace Clock

def emit (K : Clock p r A) (i : ℕ) := K.out (K.next^[i] K.start)

theorem time (K : Clock p r A) (i : ℕ) :
    (K.next^[i] K.start).val % p = i % p := by
  induction i with
  | zero => simpa using K.phase
  | succ i ih =>
    rw [iterate_succ_apply',K.tick]
    exact (show (K.next^[i] K.start).val ≡ i [MOD p] from ih).add_right 1

/-- After filling the table, every output must repeat one a fixed
multiple of p earlier. -/
theorem repeats (K : Clock p r A) :
    ∃ P : ℕ, 0 < P ∧ P ≤ p*r ∧ p ∣ P ∧ ∀ i ≥ p*r, K.emit i = K.emit (i-P) := by
  have collision : ∃ j k : ℕ, j < k ∧ k ≤ p*r ∧
      K.next^[j] K.start = K.next^[k] K.start := by
    by_contra! no
    have le : (range (p*r+1)).card ≤ (univ : Finset (Fin (p*r))).card := by
      apply card_le_card_of_injOn (fun i => K.next^[i] K.start) (fun _ _ => mem_univ _)
      intro i hi j hj e
      have := mem_range.mp hi
      have := mem_range.mp hj
      rcases lt_trichotomy i j with l | eq | l
      · exact (no i j l (by omega) e).elim
      · exact eq
      exact (no j i l (by omega) e.symm).elim
    simp at le
    omega
  obtain ⟨j,k,lt,le,e⟩ := collision
  have same : j ≡ k [MOD p] := by
    unfold Nat.ModEq
    rw [← K.time j,← K.time k,e]
  refine ⟨k-j,by omega,by omega,(Nat.modEq_iff_dvd' lt.le).mp same,?_⟩
  intro i big
  unfold emit
  rw [show i-(k-j) = i-k+j by omega,← repeat_later K.next e.symm (le.trans big)]

def jump (L P : ℕ) (pos : 0 < P) (bound : P ≤ L) (i : Fin L) : Fin L :=
  if h : i.val+1 < L then ⟨i.val+1,h⟩ else ⟨L-P,by omega⟩

theorem jump_first (pos : 0 < P) (bound : P ≤ L) {i : ℕ} (hi : i < L) :
    (jump L P pos bound)^[i] ⟨0,pos.trans_le bound⟩ = ⟨i,hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',ih (by omega)]
    simp [jump,hi]

theorem jump_return (pos : 0 < P) (bound : P ≤ L) :
    (jump L P pos bound)^[L] ⟨0,pos.trans_le bound⟩ =
      (jump L P pos bound)^[L-P] ⟨0,pos.trans_le bound⟩ := by
  have h : 0 < L := pos.trans_le bound
  have end' : L-1+1 = L := by omega
  calc
    _ = (jump L P pos bound)^[L-1+1] ⟨0,h⟩ := by rw [end']
    _ = _ := by
      rw [iterate_succ_apply',jump_first pos bound (by omega),jump_first pos bound (by omega)]
      simp [jump,end']

def loop (word : ℕ → A) (pos : 0 < P) (bound : P ≤ p*r) (div : p ∣ P) :
    Clock p r A where
  start := ⟨0,pos.trans_le bound⟩
  phase := by simp
  next := jump _ _ pos bound
  tick i := by
    unfold jump
    split
    · rfl
    rename_i h
    change (p*r-P) % p = _
    have eq : i.val+1 = p*r := by omega
    rw [eq]
    exact (Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr (by rwa [Nat.sub_sub_self bound])
  out i := word i.val

theorem loop_agrees {word : ℕ → A} (pos : 0 < P) (bound : P ≤ p*r) (div : p ∣ P)
    {n : ℕ} (same : ∀ i, p*r ≤ i → i < n → word i = word (i-P)) (i : ℕ) (lt : i < n) :
    (loop word pos bound div).emit i = word i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < p*r
    · simp only [emit,loop,jump_first pos bound small]
    have big := le_of_not_gt small
    have eq : (loop word pos bound div).emit i = (loop word pos bound div).emit (i-P) := by
      have move := repeat_later _ (jump_return pos bound) big
      rw [show i-p*r+(p*r-P) = i-P by omega] at move
      exact congrArg (loop word pos bound div).out move
    exact eq.trans ((ih (i-P) (by omega) (by omega)).trans (same i big lt).symm)

theorem trace_iff (word : ℕ → A) (p r n : ℕ) :
    (∃ K : Clock p r A, ∀ i < n, K.emit i = word i) ↔
      ∃ P : ℕ, 0 < P ∧ P ≤ p*r ∧ p ∣ P ∧
        ∀ i, p*r ≤ i → i < n → word i = word (i-P) := by
  constructor
  · rintro ⟨K,ok⟩
    obtain ⟨P,pos,le,div,same⟩ := K.repeats
    refine ⟨P,pos,le,div,fun i big lt => ?_⟩
    rw [← ok i lt,← ok (i-P) (by omega),same i big]
  · rintro ⟨P,pos,le,div,same⟩
    exact ⟨_,loop_agrees pos le div same⟩

end Clock
end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Controller
