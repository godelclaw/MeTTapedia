import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphPair

/-!
# Two observations of each bit and the subspaces of changes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {f : I → Bits I → Bool} {x y z m : Bits I}

def add (y z : Bits I) : Bits I := fun i => xor (y i) (z i)

def origin (I : Type*) : Bits I := fun _ => false

@[simp] theorem add_origin (y : Bits I) : add y (origin I) = y := by
  funext i; simp [add,origin]

@[simp] theorem add_self (y : Bits I) : add y y = origin I := by
  funext i; simp [add,origin]

theorem add_cancel (z : Bits I) : Function.Injective (fun y => add y z) := by
  intro u v he
  funext i
  have hh : xor (u i) (z i) = xor (v i) (z i) := congrFun he i
  cases z i <;> simp_all

def Touch (f : I → Bits I → Bool) (x y z : Bits I) :=
  ∀ i, y i ≠ z i → x i = true ∧ f i y ≠ f i z

def raw (i : I) (y : Bits I) := y i

def check (f : I → Bits I → Bool) (x : Bits I) (i : I) (y : Bits I) :=
  if x i then xor (y i) (f i y) else y i

theorem pair (f : I → Bits I → Bool) (x : Bits I) :
    Touch f x = Pairwise raw (check f x) := by
  funext y z
  apply propext
  unfold Touch Pairwise raw check
  apply forall_congr'
  intro i
  cases x i <;> cases y i <;> cases z i <;> cases f i y <;> cases f i z <;> decide

def Linear (f : I → Bits I → Bool) :=
  ∀ i y z, xor (f i y) (f i z) = f i (add y z)

theorem Linear.zero (hf : Linear f) (i) : f i (origin I) = false := by
  simpa using (hf i (origin I) (origin I)).symm

def Fixes (f : I → Bits I → Bool) (x m z : Bits I) :=
  ∀ i, z i = if x i && m i then f i z else false

theorem Linear.eq (hf : Linear f) :
    Together raw (check f x) m y z ↔ Fixes f x m (add y z) := by
  unfold Together raw check Fixes
  apply forall_congr'
  intro i
  rw [← hf]
  unfold add
  cases x i <;> cases m i <;> cases y i <;> cases z i <;>
    cases f i y <;> cases f i z <;> decide

theorem Linear.change (hf : Linear f) :
    Touch f x y z ↔ ∀ i, add y z i = true → x i = true ∧ f i (add y z) = true := by
  unfold Touch
  apply forall_congr'
  intro i
  rw [← hf]
  unfold add
  cases x i <;> cases y i <;> cases z i <;> cases f i y <;> cases f i z <;> decide

theorem Linear.translate (hf : Linear f) {S : Finset (Bits I)} (hr : z ∈ S) :
    Clique (Touch f x) S ↔ ∃ m, ∀ y ∈ S, Fixes f x m (add y z) := by
  rw [pair,agree_iff hr]
  simp_rw [hf.eq]

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
