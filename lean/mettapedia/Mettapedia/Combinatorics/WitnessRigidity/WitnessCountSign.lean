import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountLower

/-!
# Discharging the sign with a short ordinary witness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

def raw (I : Type*) [Fintype I] [DecidableEq I] := Bank.one.rows I

@[simp] theorem raw_width (I : Type*) [Fintype I] [DecidableEq I] :
    (raw I).width = Fintype.card I := by
  rw [raw,Bank.width_rows,show Bank.one.width = 1 by rfl,one_mul]

variable [Fintype W]

def Bank.num (C : Bank W) (w : W) : Fin (2^C.width) := ⟨value C.read w,value_lt _ _⟩

theorem Bank.num_bij (C : Bank W) : Function.Bijective C.num := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · exact fun _ _ he => C.sep (value_inj (congrArg Fin.val he))
  rw [Fintype.card_fin]; exact C.full

theorem initial_count (C : Bank W) (h : n < 2^C.width) :
    (univ.filter fun w => value C.read w < n).card = n := by
  refine Eq.trans ?_ (card_range n)
  apply card_bij (fun w _ => value C.read w)
  · exact fun w hw => mem_range.mpr (mem_filter.mp hw).2
  · exact fun w _ u _ he => C.sep (value_inj he)
  · intro j hj
    have hh := mem_range.mp hj
    obtain ⟨w,hw⟩ := C.num_bij.surjective ⟨j,hh.trans h⟩
    have he : value C.read w = j := congrArg Fin.val hw
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,he.trans_lt hh⟩,he⟩

def checkSign (C : Bank W) (p : ℕ) (b : Bool) (w : W) :=
  if b then decide (value C.read w < p-1) else decide (w = C.default)

theorem sign_count (C : Bank W) (hp : 1 < p) (h : p-1 < 2^C.width) (a b : Bool) :
    (∑ w, if a && checkSign C p b w then (1 : ZMod p) else 0) = weight p a b := by
  cases a with
  | false => simp [weight]
  | true =>
    cases b with
    | false => simp [checkSign,weight,polarity]
    | true =>
      simp only [Bool.true_and,checkSign,↓reduceIte,decide_eq_true_eq,sum_boole,
        weight,polarity]
      rw [initial_count C h,Nat.cast_sub (by omega),ZMod.natCast_self]
      simp

variable [Fintype Y]

def unsigned (C : Bank W) (p : ℕ) (A B : X × Y → Bool) (z : X × (Y × W)) :=
  A (left z) && checkSign C p (B (left z)) z.2.2

theorem unsigned_count (C : Bank W) (hp : 1 < p) (h : p-1 < 2^C.width)
    (A B : X × Y → Bool) (x : X) :
    ((accepts (unsigned C p A B) x).card : ZMod p) = score p A B x := by
  rw [accepts,← sum_boole,Fintype.sum_prod_type,score,tally]
  apply sum_congr rfl
  exact fun y _ => sign_count C hp h (A (x,y)) (B (x,y))

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
