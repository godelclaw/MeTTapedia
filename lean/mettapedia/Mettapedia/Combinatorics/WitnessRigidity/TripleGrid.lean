import Mettapedia.Combinatorics.WitnessRigidity.ProbeDecision

/-!
# Three literal slots per clause with a separate physical sign bit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection
open scoped Classical

noncomputable section

variable {I Y J R : Type*}

abbrev Lit (Y : Type*) := Y × Bool
abbrev Row (Y : Type*) := Fin 3 → Lit Y
abbrev Grid (Y J : Type*) := J → Row Y
abbrev Address (J R : Type*) := J × Fin 3 × Option R

def holds (y : Bits Y) (l : Lit Y) := y l.1 = l.2

def accepts (y : Bits Y) (c : Row Y) := ∃ i, holds y (c i)

def models (A : Grid Y J) (y : Bits Y) := ∀ j, accepts y (A j)

def triple (u v w : Lit Y) : Row Y := ![u,v,w]

theorem triple_iff (y : Bits Y) (u v w : Lit Y) :
    accepts y (triple u v w) ↔ holds y u ∨ holds y v ∨ holds y w := by
  simp [accepts,triple,Fin.exists_fin_succ]

def unit (i : Y) (b : Bool) : Row Y := triple (i,b) (i,b) (i,b)

@[simp] theorem unit_iff (y : Bits Y) (i : Y) (b : Bool) :
    accepts y (unit i b) ↔ y i = b := by simp [unit,triple_iff,holds]

def pack (e : Y ↪ Bits R) (A : Grid Y J) : Bits (Address J R) :=
  fun p => match p.2.2 with
    | none => (A p.1 p.2.1).2
    | some r => e (A p.1 p.2.1).1 r

theorem pack_injective (e : Y ↪ Bits R) :
    Function.Injective (pack e (J := J)) := by
  intro A B he
  funext j i
  exact Prod.ext (e.injective (funext fun r => congrFun he (j,i,some r)))
    (congrFun he (j,i,none))

/-- The extra row for i is a binary clause with its fixed literal repeated.
Only the first sign varies. The header for that literal names a variable
forced to true by the fixed part. -/
def append (A : Grid Y J) (top : Y) (f : I → Lit Y) (x : Bits I) : Grid Y (J ⊕ I) :=
  Sum.elim A (fun i => triple (top,x i) (f i) (f i))

theorem append_iff (A : Grid Y J) (top : Y) (f : I → Lit Y) (x : Bits I) (y : Bits Y)
    (ht : models A y → y top = true) :
    models (append A top f x) y ↔
      models A y ∧ ∀ i, x i = false → holds y (f i) := by
  simp only [models,append,Sum.forall,Sum.elim_inl,Sum.elim_inr,triple_iff,or_self_iff]
  apply and_congr_right
  intro h
  apply forall_congr'
  intro i
  have hh : holds y (top,x i) ↔ true = x i := by simp [holds,ht h]
  rw [hh]
  cases x i <;> simp

def sign : Address (J ⊕ I) R → Option I
  | (.inr i, j, none) => if j = 0 then some i else none
  | _ => none

def wiring (e : Y ↪ Bits R) (A : Grid Y J) (top : Y) (f : I → Lit Y) :
    Wiring I (Address (J ⊕ I) R) where
  tap := sign
  mask := pack e (append A top f (fun _ => false))

theorem sign_iff {p : Address (J ⊕ I) R} {i : I} :
    sign p = some i ↔ p = (.inr i,0,none) := by
  rcases p with ⟨j|k,h,_|r⟩ <;> simp [sign,and_comm]

theorem separate (e : Y ↪ Bits R) (A : Grid Y J) (top : Y) (f : I → Lit Y)
    (S : Finset (Address (J ⊕ I) R)) : (wiring e A top f).Separate S := by
  intro j _ k _ i hu hv
  exact (sign_iff.mp hu).trans (sign_iff.mp hv).symm

theorem realize (e : Y ↪ Bits R) (A : Grid Y J) (top : Y) (f : I → Lit Y) (x : Bits I) :
    (wiring e A top f).bit x = pack e (append A top f x) := by
  funext p
  rcases p with ⟨j|i,h,_|r⟩ <;> fin_cases h <;> simp [wiring,Wiring.bit,sign,pack,append,triple]

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
