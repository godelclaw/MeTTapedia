import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceLower
import Mettapedia.Combinatorics.WitnessRigidity.SignedSearchSend

/-!
# A matching forty-leaf communication tree and rectangle partition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

open SignedSearch

abbrev Search := Tree Word Word D

def solves (f : Word → Bool) (p : Search) :=
  ∀ x y, f x ≠ f y → x (p.output x y) ≠ y (p.output x y)

def combine (f : Word → Bool) (p q : Search) : Search :=
  alice f fun a => bob f fun b => if a = b then q else p

theorem split_correct {f g : Word → Bool} {p q : Search} (a : solves f p) (b : solves g q) :
    solves (fun x => f x ^^ g x) (combine f p q) := by
  intro x y h
  rw [combine,aout,bout]
  by_cases e : f x = f y
  · rw [ite_eq_left e]
    apply b x y
    intro v
    exact h (congrArg₂ (fun s t : Bool => s ^^ t) e v)
  · rw [ite_eq_right e]
    exact a x y e

def atBit (i : D) (x : Word) := x i

theorem get (i : D) : solves (atBit i) (.leaf i) := fun _ _ h => h

def segment (i j k : D) (x : Word) := x i ^^ (x j ^^ x k)

def part (i j k : D) := combine (atBit i) (.leaf i) (combine (atBit j) (.leaf j) (.leaf k))

theorem piece (i j k : D) : solves (segment i j k) (part i j k) :=
  split_correct (get i) (split_correct (get j) (get k))

def protocol := combine (segment 0 1 2) (part 0 1 2) (part 3 4 5)

theorem leaves : protocol.leaves = 40 := rfl

theorem equation (x : Word) : parity x = (segment 0 1 2 x ^^ segment 3 4 5 x) := by
  have e : ∀ a b c d e f : Bool,
      decide (((if a then 1 else 0) + ((if b then 1 else 0) + ((if c then 1 else 0) +
        ((if d then 1 else 0) + ((if e then 1 else 0) + (if f then 1 else 0)))))) % 2 = 1) =
      ((a ^^ (b ^^ c)) ^^ (d ^^ (e ^^ f))) := by decide +kernel
  have n : (univ.filter fun i => x i = true).card = ∑ i, if x i then 1 else 0 := by simp
  rw [parity,n]
  simp only [D,Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]
  exact e (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem correct : solves parity protocol := by
  intro x y h
  rw [equation,equation] at h
  exact split_correct (piece 0 1 2) (piece 3 4 5) x y h

def attainable (n : ℕ) := ∃ (K : Type) (_ : Fintype K), Fintype.card K = n ∧ Nonempty (Split six K)

theorem realization (p : Search) (h : solves parity p) : attainable p.leaves := by
  let S := fun i : D => fun x y : Word => parity x ≠ parity y → x i ≠ y i
  obtain ⟨K,_,l,A,B,v,g,t⟩ := tiles p S h
  refine ⟨K,‹Fintype K›,v,⟨⟨fun i => A i ∩ words true,fun i => B i ∩ words false,l,?_,?_⟩⟩⟩
  · intro i x hx y hy
    obtain ⟨a,u⟩ := mem_inter.mp hx
    obtain ⟨b,w⟩ := mem_inter.mp hy
    apply g i x a y b
    rw [(mem_words _ _).mp u,(mem_words _ _).mp w]
    decide
  · intro x hx y hy
    obtain ⟨i,⟨a,b⟩,s⟩ := t x y
    exact ⟨i,⟨mem_inter.mpr ⟨a,hx⟩,mem_inter.mpr ⟨b,hy⟩⟩,
      fun j hj => s j ⟨(mem_inter.mp hj.1).1,(mem_inter.mp hj.2).1⟩⟩

theorem upper : attainable 40 := leaves ▸ realization protocol correct

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
