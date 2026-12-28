import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountLocal

/-!
# Signed counts on a full cube of witness slots
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

def weight (p : ℕ) (a b : Bool) : ZMod p := if a then polarity p b else 0

def tally [Fintype W] (p : ℕ) (yes neg : W → Bool) : ZMod p :=
  ∑ w, weight p (yes w) (neg w)

def checkRow [LinearOrder W] (D : W) (s : Finset W) (z : Row W n) :=
  decide (Legal D s z)

theorem row_tally [LinearOrder W] [Fintype W] (p n : ℕ) (D : W) (s : Finset W) :
    tally (W := Row W n) p (checkRow D s) negative = sieve p (n+1) s.card := by
  rw [← by_size]
  unfold tally weight checkRow
  simp only [decide_eq_true_eq]
  rw [← sum_filter]
  apply sum_bij (fun z _ => contents z)
  · intro z hz
    have hh := (mem_filter.mp hz).2
    exact mem_small.mpr ⟨legal_sub hh,Nat.lt_succ_of_le (legal_bound hh)⟩
  · intro z hz u hu he
    exact legal_injective (mem_filter.mp hz).2 (mem_filter.mp hu).2 he
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_small.mp ht
    obtain ⟨z,hz,he⟩ := legal_surjective D hs (Nat.le_of_lt_succ hc)
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,he⟩
  exact fun z hz => sign (mem_filter.mp hz).2 p

variable [Fintype W]

def accepts (V : X × W → Bool) (x : X) := univ.filter fun w => V (x,w) = true

def select (C : Bank W) (V : X × W → Bool) (n : ℕ) (z : X × Row W n) : Bool :=
  letI := C.order
  checkRow C.default (accepts V z.1) z.2

def score (p : ℕ) (A B : X × W → Bool) (x : X) :=
  tally p (fun w => A (x,w)) (fun w => B (x,w))

theorem select_score (hp : p.Prime) (C : Bank W) (V : X × W → Bool) (r : ℕ) (x : X) :
    score p (select C V (p^r-1)) (negative ∘ Prod.snd) x =
      if p^r ∣ (accepts V x).card then 1 else 0 := by
  let _ := C.order
  have hh := row_tally p (p^r-1) C.default (accepts V x)
  rw [Nat.sub_add_cancel (pow_pos hp.pos _),sieve_eq hp] at hh
  exact hh

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
