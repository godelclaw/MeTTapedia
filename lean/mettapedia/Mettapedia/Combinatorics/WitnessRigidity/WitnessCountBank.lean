import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountSubsets

/-!
# A witness bank has the entire Boolean cube as its image
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable [Fintype W] [Fintype Y]

structure Bank (W : Type*) [Fintype W] where
  read : List (W → Bool)
  sep : ∀ ⦃x y⦄, (∀ f ∈ read, f x = f y) → x = y
  full : Fintype.card W = 2^read.length

def Bank.width (C : Bank W) := C.read.length

def Bank.word (C : Bank W) (x : W) (i : Fin C.width) : Bool := C.read.get i x

theorem Bank.bijective (C : Bank W) : Function.Bijective C.word := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y he
    apply C.sep
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
    exact congrFun he i
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,C.full]
  rfl

def Bank.default (C : Bank W) : W := (C.bijective.surjective (fun _ => false)).choose

theorem Bank.read_default (C : Bank W) (f : W → Bool) (hf : f ∈ C.read) : f C.default = false := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
  exact congrFun (C.bijective.surjective (fun _ => false)).choose_spec i

def Bank.one : Bank Bool where
  read := [id]
  sep := fun _ _ h => h id (by simp)
  full := by decide

def Bank.prod (C : Bank W) (D : Bank Y) : Bank (W × Y) where
  read := (C.read.map fun f => f ∘ Prod.fst) ++ (D.read.map fun g => g ∘ Prod.snd)
  sep := by
    intro x y h
    apply Prod.ext
    · exact C.sep fun f hf => h _ (List.mem_append_left _ (List.mem_map.mpr ⟨f,hf,rfl⟩))
    exact D.sep fun g hg => h _ (List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩))
  full := by simp [Fintype.card_prod,C.full,D.full,pow_add]

def Bank.rows (C : Bank W) (I : Type*) [Fintype I] [DecidableEq I] : Bank (I → W) where
  read := (univ : Finset I).toList.flatMap fun i => C.read.map fun f w => f (w i)
  sep := by
    intro x y h
    funext i
    exact C.sep fun f hf => h _ (List.mem_flatMap.mpr
      ⟨i,by simp,List.mem_map.mpr ⟨f,hf,rfl⟩⟩)
  full := by
    have length (l : List I) :
        (l.flatMap fun i => C.read.map fun f (w : I → W) => f (w i)).length =
          C.width * l.length := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_cons,Nat.mul_succ]
        exact add_comm _ _
    rw [length,length_toList,card_univ,Fintype.card_fun,C.full,pow_mul]
    rfl

@[simp] theorem Bank.width_prod (C : Bank W) (D : Bank Y) :
    (C.prod D).width = C.width + D.width := by simp [width,prod]

@[simp] theorem Bank.width_rows (C : Bank W) (I : Type*) [Fintype I] [DecidableEq I] :
    (C.rows I).width = C.width * Fintype.card I := by
  have hh := (C.rows I).full
  rw [Fintype.card_fun,C.full,← pow_mul] at hh
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2) hh).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
