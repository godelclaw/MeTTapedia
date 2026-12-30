import Mettapedia.Combinatorics.WitnessRigidity.AddressMixCode

/-!
# An injective table and key encoding using a short checksum
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

abbrev Vec (Z : Type) := Z → 𝔽

variable {B Z : Type} {e : B ↪ Vec Z}

def slot (e : B ↪ Vec Z) (i : Vec Z) : Option B :=
  if h : ∃ b, e b = i then some h.choose else none

def padded (e : B ↪ Vec Z) (x : Bits (B ⊕ Z)) (i : Vec Z) : Bool :=
  match slot e i with
  | none => false
  | some b => x (.inl b)

theorem at_slot (e : B ↪ Vec Z) (b : B) : slot e (e b) = some b := by
  have hh : ∃ c, e c = e b := ⟨b,rfl⟩
  rw [slot,dite_eq_left hh,e.injective hh.choose_spec]

theorem data_bit (e : B ↪ Vec Z) (x : Bits (B ⊕ Z)) (b : B) :
    padded e x (e b) = x (.inl b) := by rw [padded,at_slot]

def axis (i : Z) : Vec Z := fun j => if i = j then 1 else 0

def weights (e : B ↪ Vec Z) : B ⊕ Z → Vec Z := Sum.elim e axis

theorem distinct (e : B ↪ Vec Z) :
    Function.Injective (fun i => (Sum.isLeft i, weights e i)) := by
  intro i j h
  cases i with
  | inl b =>
    cases j with
    | inl c => exact congrArg Sum.inl (e.injective (Prod.mk.inj h).2)
    | inr z => simp at h
  | inr z =>
    cases j with
    | inl c => simp at h
    | inr w =>
      have he : axis z = axis w := (Prod.mk.inj h).2
      have hh := congrFun he w
      by_cases hw : z = w
      · rw [hw]
      simp [axis,hw] at hh

variable [Fintype Z]

theorem axes (z : Bits Z) : sumBits axis univ z = toField z := by
  funext j
  rw [sumBits,Finset.sum_apply,sum_eq_single_of_mem j (mem_univ j)]
  · unfold toField
    cases z j <;> simp [axis]
  intro i _ h
  cases z i <;> simp [axis,h]

variable [Fintype B]

theorem checksum (e : B ↪ Vec Z) (v : Bits (B ⊕ Z)) :
    sumBits (weights e) univ v =
      sumBits e univ (v ∘ Sum.inl) + toField (v ∘ Sum.inr) := by
  rw [← axes,sumBits,Fintype.sum_sum_type]
  rfl

def encode (e : B ↪ Vec Z) : Code (B ⊕ Z) (Vec Z) where
  data := padded e
  weight := weights e
  tag := Sum.isLeft
  distinct := distinct e
  recover x y hd hk := by
    have hh : x ∘ Sum.inl = y ∘ Sum.inl := by
      funext i
      simpa only [data_bit,Function.comp_apply] using congrFun hd (e i)
    rw [checksum,checksum,hh] at hk
    have ht := congrArg toBits (add_left_cancel hk)
    rw [left,left] at ht
    funext j
    cases j with
    | inl i => exact congrFun hh i
    | inr i => exact congrFun ht i

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
