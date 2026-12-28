import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountLists

/-!
# The multiplicity forced by superlinear modular lower bounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {c h w : ℕ}

def allowance (p q c : ℕ) := charge q c + overhead p

theorem scale (hn : 0 < n) (ht : t ≤ c*n) (hh : allowance p q c ≤ h) :
    charge q t + overhead p ≤ h*n := by
  apply le_trans _ (Nat.mul_le_mul_right n hh)
  have he : 14*t + 23 ≤ (14*c+23)*n := by
    rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) (Nat.le_mul_of_pos_right _ hn)
  rw [allowance,charge,charge,Nat.add_mul _ (overhead p) n,
    Nat.add_mul _ 5 n,Nat.mul_assoc (q-1)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ he)
    (Nat.le_mul_of_pos_right _ hn)) (Nat.le_mul_of_pos_right _ hn)

def ListFloor (p t w h : ℕ) :=
  Floor (bits (Inputs t w)) p (distinct : Data t w → Bool) (h*length t w)

theorem length_pos (ht : 0 < t) (hw : 0 < w) : 0 < length t w :=
  Nat.mul_pos ht (Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos (by decide) hw))

variable {I : Type} [Fintype I] [DecidableEq I] {V : Data t w × (I → Bool) → Bool}

/-- The counting floor is explicit. Its growth rate can be supplied by
a tensor volume theorem without importing that development here. -/
theorem collision (hp : p.Prime) (ht : 0 < t) (hw : 0 < w)
    (hf : ListFloor p t w h)
    (hv : Full (ports (bits (Inputs t w)) (raw I)) V n)
    (hV : ∀ x, distinct x = true ↔ (accepts V x).card = 0)
    (hs : n ≤ c*length t w) (hc : allowance p (p^r) c ≤ h) :
    ∃ x, distinct x = false ∧ p^r ∣ (accepts V x).card ∧ p^r ≤ (accepts V x).card :=
  Floor.gates hf hp (fun _ => false) hv hV (scale (length_pos ht hw) hs hc)

theorem many (hp : p.Prime) (ht : 0 < t) (hw : 0 < w)
    (hf : ListFloor p t w h)
    (hv : Full (ports (bits (Inputs t w)) (raw I)) V n)
    (hV : ∀ x, distinct x = true ↔ (accepts V x).card = 0)
    (hs : n ≤ c*length t w) (hm : 0 < m) (hc : allowance p (m*p) c ≤ h) :
    ∃ x, distinct x = false ∧ m < (accepts V x).card := by
  have hh : p^(Nat.log p m + 1) ≤ m*p := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hm.ne')
  have he : allowance p (p^(Nat.log p m + 1)) c ≤ allowance p (m*p) c :=
    Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hh _)) _) _
  obtain ⟨x,hx,_,hd⟩ := collision hp ht hw hf hv hV hs (he.trans hc)
  exact ⟨x,hx,(Nat.lt_pow_succ_log_self hp.one_lt m).trans_le hd⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
