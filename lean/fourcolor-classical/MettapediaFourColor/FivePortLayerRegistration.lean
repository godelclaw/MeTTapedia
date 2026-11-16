import MettapediaFourColor.FivePortBoundaryRebase

/-!
# Exact registration of all ten-cycle port placements

Rotate or reflect the actual ten-cycle, retaining both ordered sets of five
ports. Every placement registers with one of sixteen role patterns. The
registration contains coordinate equalities, not a colouring hypothesis.
Pulling back one complete cycle field preserves properness and both words.
-/
namespace FourColor.FivePortLayerRegistration

open FivePortLayerCode
open FivePortLayerReflection (decode encode encode_codec)
open FivePortLayerWitness (position positions port Proper NativeColour)
open FivePortBoundaryRebase (coordinate)

def vertex (shift : Fin 10) (reverse : Bool) (i : Fin 10) : Fin 10 :=
  if reverse then shift-i else shift+i

def edge (shift : Fin 10) (reverse : Bool) (i : Fin 10) : Fin 10 :=
  if reverse then vertex shift reverse i-1 else vertex shift reverse i

theorem corners : ∀ (shift : Fin 10) (reverse : Bool) (i : Fin 10),
    (if reverse then
      edge shift reverse (i-1) = vertex shift reverse i ∧
        edge shift reverse i = vertex shift reverse i-1
    else
      edge shift reverse (i-1) = vertex shift reverse i-1 ∧
        edge shift reverse i = vertex shift reverse i) := by decide +kernel

def pull (shift : Fin 10) (reverse : Bool) (colouring : Fin 10 → NativeColour) :
    Fin 10 → NativeColour := fun i => colouring (edge shift reverse i)

theorem pull_port (shift : Fin 10) (reverse : Bool) (colouring : Fin 10 → NativeColour)
    (i : Fin 10) : port (pull shift reverse colouring) i =
      port colouring (vertex shift reverse i) := by
  have actual := corners shift reverse i
  cases reverse with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at actual
    simp only [port,pull,actual.1,actual.2]
  | true =>
    simp only [ite_true] at actual
    simp only [port,pull,actual.1,actual.2,add_comm]

theorem pull_proper (shift : Fin 10) (reverse : Bool) (colouring : Fin 10 → NativeColour)
    (proper : Proper colouring) : Proper (pull shift reverse colouring) := by
  intro i
  refine ⟨(proper (edge shift reverse i)).1,?_⟩
  have actual := corners shift reverse i
  cases reverse with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at actual
    simpa only [pull,actual.1,actual.2] using (proper (vertex shift false i)).2
  | true =>
    simp only [ite_true] at actual
    simpa only [pull,actual.1,actual.2] using (proper (vertex shift true i)).2.symm

def forms : List Nat := [31,47,55,79,87,91,93,103,107,151,155,167,171,173,179,341]

theorem forms_five : ∀ mask ∈ forms, count mask = 5 := by decide +kernel

structure Registration (source target : Fin 1024) where
  shift : Fin 10
  reverse : Bool
  outsideShift : Fin 5
  insideShift : Fin 5
  outside : ∀ i, vertex shift reverse (position source.val true i) =
    position target.val true (coordinate outsideShift reverse i)
  inside : ∀ i, vertex shift reverse (position source.val false i) =
    position target.val false (coordinate insideShift reverse i)

structure Code where
  target : Fin 1024
  shift : Fin 10
  reverse : Bool
  outsideShift : Fin 5
  insideShift : Fin 5

def candidate (source : Fin 1024) (shift : Fin 10) (reverse : Bool) : Code :=
  let moved := (decode source.val).image (vertex shift reverse)
  let target : Fin 1024 := ⟨encode moved,(encode_codec moved).1⟩
  let outside := (positions target.val true).idxOf
    (vertex shift reverse (position source.val true 0)).val
  let inside := (positions target.val false).idxOf
    (vertex shift reverse (position source.val false 0)).val
  ⟨target,shift,reverse,⟨outside % 5,Nat.mod_lt _ (by decide)⟩,
    ⟨inside % 5,Nat.mod_lt _ (by decide)⟩⟩

def candidates (source : Fin 1024) : List Code :=
  (List.finRange 10).flatMap fun shift =>
    [false,true].map fun reverse => candidate source shift reverse

def checkRegistration (source : Fin 1024) (code : Code) : Bool :=
  forms.contains code.target.val && (List.finRange 5).all (fun i =>
    decide (vertex code.shift code.reverse (position source.val true i) =
      position code.target.val true (coordinate code.outsideShift code.reverse i)) &&
    decide (vertex code.shift code.reverse (position source.val false i) =
      position code.target.val false (coordinate code.insideShift code.reverse i)))

set_option maxRecDepth 65536 in
theorem all_registered : ∀ source : Fin 1024, count source.val = 5 →
    (candidates source).any (checkRegistration source) = true := by decide +kernel

theorem supplied (source : Fin 1024) (five : count source.val = 5) :
    ∃ target : Fin 1024, target.val ∈ forms ∧ Nonempty (Registration source target) := by
  obtain ⟨code,_,checked⟩ := List.any_eq_true.mp (all_registered source five)
  simp only [checkRegistration,Bool.and_eq_true,List.contains_iff_mem] at checked
  have each := List.all_eq_true.mp checked.2
  refine ⟨code.target,checked.1,⟨⟨code.shift,code.reverse,code.outsideShift,code.insideShift,
    ?_,?_⟩⟩⟩
  · intro i
    have both := each i (List.mem_finRange i)
    simp only [Bool.and_eq_true] at both
    exact of_decide_eq_true both.1
  · intro i
    have both := each i (List.mem_finRange i)
    simp only [Bool.and_eq_true] at both
    exact of_decide_eq_true both.2

theorem registered_ports {source target : Fin 1024} (registration : Registration source target)
    (colouring : Fin 10 → NativeColour) :
    (∀ i, port (pull registration.shift registration.reverse colouring)
      (position source.val true i) = port colouring
        (position target.val true (coordinate registration.outsideShift registration.reverse i))) ∧
    (∀ i, port (pull registration.shift registration.reverse colouring)
      (position source.val false i) = port colouring
        (position target.val false
          (coordinate registration.insideShift registration.reverse i))) := by
  constructor
  · intro i
    rw [pull_port,registration.outside]
  · intro i
    rw [pull_port,registration.inside]

end FourColor.FivePortLayerRegistration
