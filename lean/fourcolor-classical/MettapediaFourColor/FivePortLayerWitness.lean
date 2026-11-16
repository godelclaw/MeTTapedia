import MettapediaFourColor.FivePortJointSupport
import MettapediaFourColor.PhysicalKempeBoundary

/-!
# A transfer entry supplies one complete Tait-coloured cycle

Both port words are read from the same generated cycle field. The exact
reference/physical palette equivalence transports those witnesses to the
native colour group. Global palette changes do not replace joint words by
their independent coordinate projections.
-/
namespace FourColor.FivePortLayerWitness

open Mettapedia.GraphTheory.FourColor
open FivePortLayerCode
open FivePortJointSupport (Kind rawWord)

abbrev ReferenceColour := _root_.FourColor.Color
abbrev PaletteChange := _root_.FourColor.EdgePerm
abbrev NativeColour := Mettapedia.GraphTheory.FourColor.Color

def toNat : ReferenceColour → Nat
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3

def fromNat : Nat → ReferenceColour
  | 1 => .c1 | 2 => .c2 | 3 => .c3 | _ => .c0

theorem toNat_fromNat (n : Nat) (small : n < 4) : toNat (fromNat n) = n := by
  interval_cases n <;> rfl

def field (edges : List Nat) (i : Fin 10) : NativeColour :=
  PhysicalKempeBoundary.palette (fromNat edges[i.val]!)

def port (colouring : Fin 10 → NativeColour) (i : Fin 10) : NativeColour :=
  colouring (i-1) + colouring i

def Proper (colouring : Fin 10 → NativeColour) : Prop :=
  ∀ i, colouring i ≠ 0 ∧ colouring (i-1) ≠ colouring i

set_option maxRecDepth 65536 in
theorem fields_valid (edges : List Nat) (member : edges ∈ fields) :
    Proper (field edges) ∧ (boundary edges).length = 10 ∧
      (∀ n ∈ boundary edges, n < 4) ∧
      ∀ i, port (field edges) i =
        PhysicalKempeBoundary.palette (fromNat (boundary edges)[i.val]!) := by
  have checked : fields.all (fun edges => decide (
      (∀ i : Fin 10, field edges i ≠ 0 ∧ field edges (i-1) ≠ field edges i) ∧
      (boundary edges).length = 10 ∧ (∀ n ∈ boundary edges, n < 4) ∧
      ∀ i : Fin 10, port (field edges) i =
        PhysicalKempeBoundary.palette (fromNat (boundary edges)[i.val]!))) = true := by
    decide +kernel
  unfold Proper
  exact of_decide_eq_true (List.all_eq_true.mp checked edges member)

set_option maxRecDepth 65536 in
theorem classify : ∀ word : Fin 5 → ReferenceColour, ∀ a : Kind,
    kind (List.ofFn (fun i => toNat (word i))) = some a.val →
      ∃ permutation : PaletteChange, ∀ i,
        PhysicalKempeBoundary.palette (word i) =
          PhysicalKempeBoundary.perm permutation (rawWord a i) := by
  decide +kernel

theorem list_codes (word : List Nat) (length : word.length = 5)
    (bounded : ∀ n ∈ word, n < 4) :
    List.ofFn (fun i : Fin 5 => toNat (fromNat word[i.val]!)) = word := by
  apply List.ext_getElem
  · simp [length]
  · intro i left right
    have inRange : i < 5 := by simpa using left
    simp only [List.getElem_ofFn]
    have actual : i < word.length := by omega
    rw [getElem!_pos word i actual]
    exact toNat_fromNat _ (bounded _ (List.getElem_mem actual))

theorem word_lift (word : List Nat) (length : word.length = 5)
    (bounded : ∀ n ∈ word, n < 4) (a : Kind) (observed : kind word = some a.val) :
    ∃ permutation : PaletteChange, ∀ i : Fin 5,
      PhysicalKempeBoundary.palette (fromNat word[i.val]!) =
        PhysicalKempeBoundary.perm permutation (rawWord a i) := by
  apply classify (fun i => fromNat word[i.val]!) a
  rwa [list_codes word length bounded]

def positions (mask : Nat) (inside : Bool) : List Nat :=
  (List.range 10).filter (fun i => mask.testBit i == inside)

def position (mask : Nat) (inside : Bool) (i : Fin 5) : Fin 10 :=
  ⟨(positions mask inside)[i.val]! % 10,Nat.mod_lt _ (by decide)⟩

theorem position_lengths : ∀ mask : Fin 1024, count mask.val = 5 → ∀ inside : Bool,
    (positions mask.val inside).length = 5 := by decide +kernel

theorem position_bound (mask : Fin 1024) (five : count mask.val = 5)
    (inside : Bool) (i : Fin 5) : (positions mask.val inside)[i.val]! < 10 := by
  have length := position_lengths mask five inside
  have small : i.val < (positions mask.val inside).length := by omega
  rw [getElem!_pos (positions mask.val inside) i.val small]
  have member := List.getElem_mem small
  exact List.mem_range.mp (List.mem_filter.mp member).1

theorem ports_length (mask : Fin 1024) (five : count mask.val = 5)
    (inside : Bool) (word : List Nat) : (ports mask.val inside word).length = 5 := by
  simpa only [ports,List.length_map,positions] using position_lengths mask five inside

theorem ports_bounded (mask : Nat) (inside : Bool) (word : List Nat)
    (length : word.length = 10) (bounded : ∀ n ∈ word, n < 4) :
    ∀ n ∈ ports mask inside word, n < 4 := by
  intro n member
  obtain ⟨i,selected,rfl⟩ := List.mem_map.mp member
  have range := List.mem_range.mp (List.mem_filter.mp selected).1
  have small : i < word.length := by omega
  rw [getElem!_pos word i small]
  exact bounded _ (List.getElem_mem small)

theorem ports_get (mask : Fin 1024) (five : count mask.val = 5) (inside : Bool)
    (word : List Nat) (i : Fin 5) :
    (ports mask.val inside word)[i.val]! = word[(positions mask.val inside)[i.val]!]! := by
  have length := position_lengths mask five inside
  have small : i.val < (positions mask.val inside).length := by omega
  change ((positions mask.val inside).map (fun j => word[j]!))[i.val]! = _
  rw [getElem!_pos ((positions mask.val inside).map (fun j => word[j]!)) i.val
    (by simpa only [List.length_map] using small),List.getElem_map,
    getElem!_pos (positions mask.val inside) i.val small]

theorem observation (mask : Fin 1024) (five : count mask.val = 5) (inside : Bool)
    (edges : List Nat) (member : edges ∈ fields) (i : Fin 5) :
    port (field edges) (position mask.val inside i) =
      PhysicalKempeBoundary.palette (fromNat (ports mask.val inside (boundary edges))[i.val]!) := by
  have decoded := (fields_valid edges member).2.2.2 (position mask.val inside i)
  rw [ports_get mask five inside]
  simpa only [position,Nat.mod_eq_of_lt (position_bound mask five inside i)] using decoded

theorem entry_witness (mask : Fin 1024) (five : count mask.val = 5) (a b : Kind)
    (joint : (a.val,b.val) ∈ relation mask.val) :
    ∃ colouring : Fin 10 → NativeColour, Proper colouring ∧
      ∃ outsidePalette insidePalette : PaletteChange,
        (∀ i, port colouring (position mask.val true i) =
          PhysicalKempeBoundary.perm outsidePalette (rawWord a i)) ∧
        (∀ i, port colouring (position mask.val false i) =
          PhysicalKempeBoundary.perm insidePalette (rawWord b i)) := by
  rw [relation,List.mem_eraseDups] at joint
  obtain ⟨edges,member,observed⟩ := List.mem_filterMap.mp joint
  cases outside : kind (ports mask.val true (boundary edges)) with
  | none => simp [outside] at observed
  | some x =>
    cases inside : kind (ports mask.val false (boundary edges)) with
    | none => simp [outside,inside] at observed
    | some y =>
      simp only [outside,inside,Option.some.injEq,Prod.mk.injEq] at observed
      obtain ⟨rfl,rfl⟩ := observed
      have valid := fields_valid edges member
      obtain ⟨outPermutation,outWord⟩ := word_lift _ (ports_length mask five true _)
        (ports_bounded mask.val true _ valid.2.1 valid.2.2.1) a outside
      obtain ⟨inPermutation,inWord⟩ := word_lift _ (ports_length mask five false _)
        (ports_bounded mask.val false _ valid.2.1 valid.2.2.1) b inside
      refine ⟨field edges,valid.1,outPermutation,inPermutation,?_,?_⟩
      · intro i
        exact (observation mask five true edges member i).trans (outWord i)
      · intro i
        exact (observation mask five false edges member i).trans (inWord i)

end FourColor.FivePortLayerWitness
