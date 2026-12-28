import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetFork

/-!
# Binary cost amplification at every negation budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable (t : Rule) (A : Full X) (B : Full Y) (C : Full Z)

theorem fork_window :
    Window (fork t A B C).toBlock C.toBlock (fun z => (A.hi,B.lo,z)) := by
  have a := axisZ (P := A.raw) (Q := B.raw) (R := C.raw) A.hi B.lo
  exact ⟨sliceZ t A B C,a.inputs,a.bound.trans C.size⟩

theorem fork_flanked :
    Flanked (fork t A B C).toBlock C.toBlock (fun z => (A.hi,B.lo,z)) A.toBlock B.toBlock := by
  intro z
  constructor
  · intro hz
    have a := axisX (P := A.raw) (Q := B.raw) (R := C.raw) B.lo z
    exact ⟨fun x => (x,B.lo,z),⟨sliceX t A B C z hz,a.inputs,a.bound.trans A.size⟩,
      fun x => seen_pack (A.top x) (self_seen _ _) (self_seen _ _)⟩
  · intro hz
    have a := axisY (P := A.raw) (Q := B.raw) (R := C.raw) A.hi z
    exact ⟨fun y => (A.hi,y,z),⟨sliceY t A B C z hz,a.inputs,a.bound.trans B.size⟩,
      fun y => seen_pack (self_seen _ _) (B.bottom y) (self_seen _ _)⟩

theorem fork_hard {k r : ℕ} (ha : Hard A.toBlock k r) (hb : Hard B.toBlock k r)
    (hc : Hard C.toBlock 0 r) : Hard (fork t A B C).toBlock (k+1) r :=
  (fork_window t A B C).step hc (fork_flanked t A B C) ha hb

def Domain (X : Type*) : ℕ → Type _
  | 0 => X
  | k+1 => Domain X k × Domain X k × X

def copies : (k : ℕ) → Full (Domain X k)
  | 0 => A
  | k+1 => fork t (copies k) (copies k) A

theorem copies_width (k : ℕ) : (copies t A k).width + A.width = 2^(k+1) * A.width := by
  induction k with
  | zero => change A.width + A.width = 2^1 * A.width; simp [two_mul]
  | succ k ih =>
    change (copies t A k).width + (copies t A k).width + A.width + A.width = _
    rw [pow_succ _ (k+1),Nat.mul_comm _ 2,Nat.mul_assoc,two_mul]
    omega

theorem amplification {r : ℕ} (h : Hard A.toBlock 0 r) (k : ℕ) :
    Hard (copies t A k).toBlock k r := by
  induction k with
  | zero => exact h
  | succ k ih => exact fork_hard t _ _ _ ih ih h

theorem Cost.tree {S : Pool X} {f : X → Bool} {i v d : ℕ}
    (hv : Cost S f i v) (hdemand : Essential S f d) : d ≤ v + 1 := by
  obtain ⟨T,ht,ho⟩ := hv
  have hm : (live (Empty.elim : Empty → X) (start S)).card ≤ 0 := by
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w h
    obtain ⟨x,y,hne⟩ := (mem_filter.mp h).2
    exact x.elim
  obtain ⟨_,_,_,_,_,hs⟩ := ht.transfer (Empty.elim : Empty → X)
  obtain ⟨U,hu,hd,hc⟩ := hs {f} (singleton_subset_iff.mpr ho)
  have hd' := hdemand U hu hd
  have hv' := (card_le_card (live_mono _ hu)).trans hm
  have hh' := split_count (Empty.elim : Empty → X) U
  rw [one_loss] at hc
  split at hc <;> omega

/-- If every monotone circuit needs at least L binary gates, every
k-negation circuit on the iterated function needs at least L plus
the increase in essential width, even with arbitrary reuse. -/
theorem additive {L k i n : ℕ} (h : ∀ ⦃j⦄, Cost A.raw A.out 0 j → L ≤ j)
    (hi : i ≤ k) (hc : Cost (copies t A k).raw (copies t A k).out i n) :
    L + (copies t A k).width ≤ n + A.width := by
  have hh : Hard A.toBlock 0 (L + 1 - A.width) := by
    intro u v hu hv
    obtain rfl := Nat.eq_zero_of_le_zero hu
    have hl := h hv
    change A.width + _ ≤ v + 1
    have hw := Cost.tree hv A.needed
    omega
  have he := amplification t A hh k hi hc
  change (copies t A k).width + _ ≤ n + 1 at he
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
