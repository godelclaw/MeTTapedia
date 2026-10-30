import MettapediaFourColor.EulerianSpherePlanarity
import MettapediaFourColor.PermutationFirstReturnSupported
import Mettapedia.GraphTheory.FourColor.MapEulerDefect

/-!
# The alternating four-spoke obstruction

There are two disjoint connections between opposite ends of a four-spoke
star. Each connection is either one vertex or one edge. Contracting the
unmarked rotation arcs leaves the following four small ribbon graphs.
In all four, the last spoke joins two different faces within one component.
The result is a geometric obstruction, independent of colouring.
-/

namespace FourColor.FourSpokeObstruction

set_option maxRecDepth 10000

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24MapEulerBound GoertzelV24WordReachability
open GoertzelV24OrderedCutFaceReturnProfile
open EmbeddedPermutationCore

def active (b c : Bool) (i : Fin 12) : Prop :=
  i.val < 8 ∨ (b = true ∧ (i = 8 ∨ i = 10)) ∨
    (c = true ∧ (i = 9 ∨ i = 11))

instance (b c : Bool) : DecidablePred (active b c) := fun _ => inferInstanceAs
  (Decidable (_ ∨ (_ ∧ _) ∨ (_ ∧ _)))

def turn (b c : Bool) : Perm (Fin 12) :=
  swap 0 1 * swap 1 2 * swap 2 3 *
    (if b then swap 4 8 * swap 6 10 else swap 4 6) *
    (if c then swap 5 9 * swap 7 11 else swap 5 7)

def rest (b c : Bool) : List (Fin 12 × Fin 12) :=
  [(0,4),(1,5),(2,6)] ++ (if b then [(8,10)] else []) ++
    (if c then [(9,11)] else [])

def edges (b c : Bool) : List (Fin 12 × Fin 12) := (3,7) :: rest b c

theorem turn_preserves : ∀ b c i, active b c (turn b c i) ↔ active b c i := by
  decide

theorem turn_base : ∀ b c (i : Fin 4),
    turn b c ⟨i.val,by omega⟩ = ⟨(i+1).val,by omega⟩ := by
  decide +kernel

theorem edges_active : ∀ b c e, e ∈ edges b c → active b c e.1 ∧ active b c e.2 := by
  decide

theorem edges_distinct : ∀ b c e, e ∈ edges b c → e.1 ≠ e.2 := by
  decide

theorem edges_count : ∀ b c,
    2 * (edges b c).length = Fintype.card {i // active b c i} := by
  intro b c
  rw [Fintype.card_of_subtype (Finset.univ.filter (active b c)) (by simp)]
  cases b <;> cases c <;> decide +kernel

theorem rest_fresh : ∀ b c,
    swapProduct (rest b c) 3 = 3 ∧ swapProduct (rest b c) 7 = 7 := by
  decide

theorem separated_faces : ∀ b c,
    ¬ (turn b c * swapProduct (rest b c)).SameCycle 3 7 := by
  decide

def vertexCode (b c : Bool) (i : Fin 12) : Fin 5 :=
  ![0,0,0,0,1,2,if b then 3 else 1,if c then 4 else 2,1,2,3,4] i

def flip (i : Fin 12) : Fin 12 := ![4,5,6,7,0,1,2,3,10,11,8,9] i

theorem flip_active : ∀ b c i, active b c i → active b c (flip i) := by
  decide +kernel

theorem endpoints_determine : ∀ b c i j, active b c i → active b c j →
    vertexCode b c i = vertexCode b c j →
    vertexCode b c (flip i) = vertexCode b c (flip j) →
    i = j ∨ (i.val < 8 ∧ j.val < 8) := by
  intro b c i j hi hj hs ht
  cases b <;> cases c <;> fin_cases i <;> fin_cases j <;>
    simp_all [active,vertexCode,flip]

theorem edge_product : ∀ b c i, active b c i → swapProduct (edges b c) i = flip i := by
  decide +kernel

theorem two_marks : ∀ b c i, active b c i → 4 ≤ i.val →
    turn b c i ≠ i ∧ ∀ j, active b c j →
      (vertexCode b c j = vertexCode b c i ↔ j = i ∨ j = turn b c i) := by
  decide +kernel

abbrev Index (b c : Bool) := {i // active b c i}

def base (b c : Bool) (i : Fin 8) : Index b c :=
  ⟨⟨i.val,by omega⟩,Or.inl i.isLt⟩

def diagonalZero (b c : Bool) (h : b = true) : Index b c × Index b c :=
  (⟨8,Or.inr (Or.inl ⟨h,Or.inl rfl⟩)⟩,⟨10,Or.inr (Or.inl ⟨h,Or.inr rfl⟩)⟩)

def diagonalOne (b c : Bool) (h : c = true) : Index b c × Index b c :=
  (⟨9,Or.inr (Or.inr ⟨h,Or.inl rfl⟩)⟩,⟨11,Or.inr (Or.inr ⟨h,Or.inr rfl⟩)⟩)

def restIndex (b c : Bool) : List (Index b c × Index b c) :=
  [(base b c 0,base b c 4),(base b c 1,base b c 5),(base b c 2,base b c 6)] ++
    (if h : b = true then [diagonalZero b c h] else []) ++
    (if h : c = true then [diagonalOne b c h] else [])

def edgesIndex (b c : Bool) : List (Index b c × Index b c) :=
  (base b c 3,base b c 7) :: restIndex b c

def turnIndex (b c : Bool) : Perm (Index b c) :=
  (turn b c).subtypePerm (turn_preserves b c)

theorem restIndex_values (b c : Bool) :
    (restIndex b c).map (fun p => (p.1.val,p.2.val)) = rest b c := by
  cases b <;> cases c <;> rfl

theorem edgesIndex_values (b c : Bool) :
    (edgesIndex b c).map (fun p => (p.1.val,p.2.val)) = edges b c := by
  simp only [edgesIndex,List.map_cons,restIndex_values]
  rfl

theorem edgesIndex_count (b c : Bool) :
    2 * (edgesIndex b c).length = Fintype.card (Index b c) := by
  have lengths := congrArg List.length (edgesIndex_values b c)
  simp only [List.length_map] at lengths
  rw [lengths]
  exact edges_count b c

theorem edgesIndex_distinct (b c : Bool) (p : Index b c × Index b c)
    (member : p ∈ edgesIndex b c) : p.1 ≠ p.2 := by
  have image : (p.1.val,p.2.val) ∈
      (edgesIndex b c).map (fun q => (q.1.val,q.2.val)) :=
    List.mem_map.mpr ⟨p,member,rfl⟩
  rw [edgesIndex_values] at image
  exact fun equal => edges_distinct b c _ image (congrArg Subtype.val equal)

def inclusion (b c : Bool) : Index b c ↪ Fin 12 := ⟨Subtype.val,Subtype.val_injective⟩

theorem edgesIndex_flip (b c : Bool) (i : Index b c) :
    (swapProduct (edgesIndex b c) i).val = flip i.val := by
  have mapped := product_image (inclusion b c) (edgesIndex b c) i
  change swapProduct ((edgesIndex b c).map (fun p => (p.1.val,p.2.val))) i.val = _ at mapped
  rw [edgesIndex_values,edge_product b c i.val i.2] at mapped
  exact mapped.symm

theorem restIndex_fresh (b c : Bool) :
    swapProduct (restIndex b c) (base b c 3) = base b c 3 ∧
    swapProduct (restIndex b c) (base b c 7) = base b c 7 := by
  constructor
  all_goals
    apply Subtype.ext
    have mapped := product_image (inclusion b c) (restIndex b c)
    simp only [mapEdges,inclusion,Function.Embedding.coeFn_mk,restIndex_values] at mapped
    first
    | exact ((mapped (base b c 3)).symm.trans (rest_fresh b c).1)
    | exact ((mapped (base b c 7)).symm.trans (rest_fresh b c).2)

theorem separated_facesIndex (b c : Bool) :
    ¬ (turnIndex b c * swapProduct (restIndex b c)).SameCycle (base b c 3) (base b c 7) := by
  intro same
  apply separated_faces b c
  apply sameCycle_image _ (inclusion b c) _ _ same
  intro i
  have mapped := product_image (inclusion b c) (restIndex b c) i
  change swapProduct ((restIndex b c).map (fun p => (p.1.val,p.2.val))) i.val = _ at mapped
  rw [restIndex_values] at mapped
  change turn b c (swapProduct (rest b c) i.val) =
    turn b c (swapProduct (restIndex b c) i).val
  exact congrArg (turn b c) mapped

/-- Before the final spoke is attached, its ends already lie in one
component, via the hub, the second spoke and the second opposite link. -/
theorem rest_connected (b c : Bool) :
    WordReachable (turnIndex b c :: swapGenerators (restIndex b c))
      (base b c 3) (base b c 7) := by
  have rotation (x y : Index b c) (eq : turnIndex b c x = y) :
      WordReachable (turnIndex b c :: swapGenerators (restIndex b c)) x y := by
    simpa only [eq] using wordReachable_step
      (L := turnIndex b c :: swapGenerators (restIndex b c)) List.mem_cons_self x
  have hub : WordReachable (turnIndex b c :: swapGenerators (restIndex b c))
      (base b c 3) (base b c 1) := by
    have steps := wordReachable_pow
      (L := turnIndex b c :: swapGenerators (restIndex b c))
      List.mem_cons_self (base b c 3) 2
    have eq : (turnIndex b c ^ 2) (base b c 3) = base b c 1 := by
      apply Subtype.ext
      cases b <;> cases c <;> decide +kernel
    rwa [eq] at steps
  have spoke := edge_reachable (turnIndex b c) (restIndex b c)
    (base b c 1,base b c 5) (by simp [restIndex])
  apply hub.trans (spoke.trans _)
  cases c
  · apply rotation
    apply Subtype.ext
    cases b <;> decide +kernel
  · have first := rotation (base b true 5) (diagonalOne b true rfl).1 (by
      apply Subtype.ext
      cases b <;> decide +kernel)
    have link := edge_reachable (turnIndex b true) (restIndex b true)
      (diagonalOne b true rfl) (by simp [restIndex])
    have last := rotation (diagonalOne b true rfl).2 (base b true 7) (by
      apply Subtype.ext
      cases b <;> decide +kernel)
    exact first.trans (link.trans last)

end FourColor.FourSpokeObstruction
