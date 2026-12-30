import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableReach

/-!
# Residual agreement forces data, key and offset without a parity check
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] [Fintype I] {C : Code I X} {P : Finset I}
variable {p : ℕ} {x y : Bits I}

variable {Y : Type} [Fintype Y] {U : Finset Y} {a b : Bits Y}
variable {u : Y → Table p X} {ι : X ↪ ZMod p}

def slot (ι : X ↪ ZMod p) (j : ZMod p) : Option X :=
  if h : ∃ i, ι i = j then some h.choose else none

def put (ι : X ↪ ZMod p) (x : Bits X) (j : ZMod p) : Bool :=
  match slot ι j with
  | none => false
  | some i => x i

omit [AddCommGroup X] in
theorem retrieve (ι : X ↪ ZMod p) (x : Bits X) (i : X) : put ι x (ι i) = x i := by
  have he : ∃ j, ι j = ι i := ⟨i,rfl⟩
  rw [put,slot,dite_eq_left he,ι.injective he.choose_spec]

def config (C : Code I X) (ι : X ↪ ZMod p) (x : Bits I) (t : Table p X) : View p X :=
  ⟨put ι (C.data x),C.key x,lookup t (C.key x)⟩

def good (C : Code I X) (ι : X ↪ ZMod p) (u : Y → Table p X) (x : Bits I) (a : Bits Y) :=
  value (put ι (C.data x)) (lookup (sumBits u univ a) (C.key x)) = true

def test (C : Code I X) (ι : X ↪ ZMod p) (u : Y → Table p X) (w : Bits (I ⊕ Y)) :=
  good C ι u (w ∘ Sum.inl) (w ∘ Sum.inr)

theorem split (C : Code I X) (ι : X ↪ ZMod p) (u : Y → Table p X) (U : Finset Y)
    (x : Bits I) (a b : Bits Y) :
    good C ι u x (splice U a b) ↔
      ok (config C ι x (sumBits u U a)) (sumBits u Uᶜ b) := by
  simp only [good,config,AddressMix.join,ok,add]

theorem response (hp : 3 < p) (hu : Function.Surjective (sumBits u Uᶜ))
    (hf : ∀ c, good C ι u x (splice U a c) ↔ good C ι u y (splice U b c)) :
    x = y ∧ lookup (sumBits u U a) (C.key x) = lookup (sumBits u U b) (C.key y) := by
  have hh : config C ι x (sumBits u U a) = config C ι y (sumBits u U b) := by
    apply identify hp
    intro t
    obtain ⟨c,rfl⟩ := hu t
    simpa only [split] using hf c
  refine ⟨C.recover x y ?_ (congrArg View.key hh),congrArg View.offset hh⟩
  funext i
  simpa only [config,retrieve] using congrFun (congrArg View.data hh) (ι i)

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
