import Mettapedia.GraphTheory.FourColor.L0WiredCapFinite

/-! # Exhaustive noncrossing matchings on seven ordered ports

Fixed points represent inactive ports. This is a classification of possible
physical endpoint involutions, not an existence claim about a recolouring.
-/

namespace Mettapedia.GraphTheory.FourColor.L0WiredCapFinite

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def NoncrossingSix (m : Fin 6 → Fin 6) : Prop :=
  ∀ a b : Fin 6, ¬ (min a (m a) < min b (m b) ∧
    min b (m b) < max a (m a) ∧ max a (m a) < max b (m b))
  deriving Decidable

def sixMate (i : Fin 51) (p : Fin 6) : Fin 6 :=
  ⟨readDecimal L0WiredCapData.mateSixData (6*i.val+p.val) 1 % 6,
    Nat.mod_lt _ (by decide)⟩

def sixKey (m : Fin 6 → Fin 6) : Nat :=
  (List.finRange 6).foldl (fun n p => 6*n+(m p).val) 0

def locateSix (key : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
      let mid := (lo+hi)/2
      let value := readDecimal L0WiredCapData.mateSixKeyData (5*mid) 5
      if value < key then locateSix key fuel (mid+1) hi
      else if key < value then locateSix key fuel lo mid else mid

def sixIndex (m : Fin 6 → Fin 6) : Fin 51 :=
  ⟨locateSix (sixKey m) 6 0 51 % 51,Nat.mod_lt _ (by decide)⟩

private theorem six_permutation_covered : ∀ m : Equiv.Perm (Fin 6),
    Function.Involutive m → NoncrossingSix m → ∀ p, m p = sixMate (sixIndex m) p := by
  unfold Function.Involutive
  decide +kernel


theorem six_mates_complete (m : Equiv.Perm (Fin 6))
    (inv : Function.Involutive m) (nc : NoncrossingSix m) :
    ∀ p, m p = sixMate (sixIndex m) p := six_permutation_covered m inv nc

end Mettapedia.GraphTheory.FourColor.L0WiredCapFinite
