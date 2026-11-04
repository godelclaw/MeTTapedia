import MettapediaFourColor.FanHoleStar
import Mathlib.GroupTheory.Perm.ViaEmbedding
import MettapediaFourColor.EulerianDartDeletion

/-!
# Native fan filling of a pentagonal or hexagonal hole

Contract the root spoke and remove the two resulting triangular digons.
Two face transpositions leave the other spokes as the fan diagonals.
Exactly six original darts disappear; retained rim edges and all exterior
face incidences remain explicit. No colouring is used in the construction.
-/

namespace FourColor.FanHoleStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry

noncomputable section

abbrev Position (n : ℕ) := Fin 4 × Fin n

variable {n : ℕ} [NeZero n]

/-- The root and its two incident triangular faces determine the surgery. -/
def faceSwap : Perm (Position n) :=
  swap (1,1) (2,1) * swap (0,-1) (2,0)

def erasedPositions : Finset (Position n) :=
  Finset.univ.filter fun p => p.1.val < 2 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.2 = -1)

/-- Only the first three rows have a prescribed facial successor. -/
def innerFace (p : Position n) : Position n :=
  if p.1 = 0 then (2,p.2) else if p.1 = 1 then (0,p.2+1) else (1,p.2-1)

def reversePosition (p : Position n) : Position n := (![1,0,3,2] p.1,p.2)

def LocalFacts (m : ℕ) [NeZero m] : Prop :=
  Function.Involutive (faceSwap (n := m)) ∧
  (erasedPositions (n := m)).card = 6 ∧
  (∀ p ∈ erasedPositions (n := m), (faceSwap p).1 ≠ 3) ∧
  (∀ p ∈ erasedPositions (n := m), faceSwap (innerFace (faceSwap p)) ∈ erasedPositions) ∧
  (∀ p ∈ erasedPositions (n := m), reversePosition p ∈ erasedPositions)

private theorem fiveFacts : LocalFacts 5 := by
  unfold LocalFacts Function.Involutive
  decide +kernel
private theorem sixFacts : LocalFacts 6 := by
  unfold LocalFacts Function.Involutive
  decide +kernel

theorem localFacts (allowed : n = 5 ∨ n = 6) : LocalFacts n := by
  rcases allowed with rfl | rfl
  · exact fiveFacts
  · exact sixFacts

theorem faceSwap_involutive (allowed : n = 5 ∨ n = 6) :
    Function.Involutive (faceSwap (n := n)) := (localFacts allowed).1

theorem erasedPositions_card (allowed : n = 5 ∨ n = 6) :
    (erasedPositions (n := n)).card = 6 := (localFacts allowed).2.1

theorem erased_inner (allowed : n = 5 ∨ n = 6) :
    ∀ p ∈ erasedPositions (n := n), (faceSwap p).1 ≠ 3 := (localFacts allowed).2.2.1

theorem erased_face (allowed : n = 5 ∨ n = 6) : ∀ p ∈ erasedPositions (n := n),
    faceSwap (innerFace (faceSwap p)) ∈ erasedPositions := (localFacts allowed).2.2.2.1

theorem erased_reverse (allowed : n = 5 ∨ n = 6) :
    ∀ p ∈ erasedPositions (n := n), reversePosition p ∈ erasedPositions :=
  (localFacts allowed).2.2.2.2

attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))

def chartEmbedding : Position n ↪ R.D := ⟨chart R d,chart_injective R d geometry arity allowed boundary⟩

def surgerySwap : Perm R.D := faceSwap.viaEmbedding (chartEmbedding R d geometry arity allowed boundary)

theorem surgerySwap_chart (p : Position n) :
    surgerySwap R d geometry arity allowed boundary (chart R d p) = chart R d (faceSwap p) :=
  Perm.viaEmbedding_apply _ _ p

theorem surgerySwap_involutive : Function.Involutive (surgerySwap R d geometry arity allowed boundary) := by
  intro x
  by_cases hit : x ∈ Set.range (chart (n := n) R d)
  · obtain ⟨p,rfl⟩ := hit
    rw [surgerySwap_chart,surgerySwap_chart,faceSwap_involutive allowed]
  · have fixed : surgerySwap R d geometry arity allowed boundary x = x :=
      Perm.viaEmbedding_apply_of_notMem _ _ _ hit
    rw [fixed,fixed]

def removed : Finset R.D := (erasedPositions (n := n)).image (chart R d)

def keep (x : R.D) : Prop := x ∉ removed (n := n) R d

include geometry arity allowed boundary in
theorem removed_card : (removed (n := n) R d).card = 6 := by
  rw [removed,Finset.card_image_of_injective _ (chart_injective R d geometry arity allowed boundary),
    erasedPositions_card allowed]

include geometry arity allowed in
theorem face_chart (p : Position n) (inner : p.1 ≠ 3) :
    R.phi (chart R d p) = chart R d (innerFace p) := by
  obtain ⟨a,i⟩ := p
  fin_cases a
  · rfl
  · exact face_reverse R d geometry arity allowed i
  · exact face_rim R d geometry arity allowed i
  · exact False.elim (inner rfl)

def exchangedFace : Perm R.D :=
  surgerySwap R d geometry arity allowed boundary * R.phi * surgerySwap R d geometry arity allowed boundary

theorem exchanged_cube (x : R.D) :
    exchangedFace R d geometry arity allowed boundary
      (exchangedFace R d geometry arity allowed boundary
        (exchangedFace R d geometry arity allowed boundary x)) = x := by
  have cancel : ∀ x, surgerySwap R d geometry arity allowed boundary
    (surgerySwap R d geometry arity allowed boundary x) = x :=
      surgerySwap_involutive R d geometry arity allowed boundary
  simp only [exchangedFace,Perm.mul_apply,cancel,triangular R geometry]

theorem removed_face_closed (x : R.D) (hx : x ∈ removed (n := n) R d) :
    exchangedFace R d geometry arity allowed boundary x ∈ removed (n := n) R d := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  simp only [exchangedFace,Perm.mul_apply,surgerySwap_chart]
  rw [face_chart R d geometry arity allowed _ (erased_inner allowed p hp),surgerySwap_chart]
  exact Finset.mem_image.mpr ⟨_,erased_face allowed p hp,rfl⟩

theorem keep_face_iff (x : R.D) : keep (n := n) R d x ↔
    keep (n := n) R d (exchangedFace R d geometry arity allowed boundary x) := by
  constructor
  · intro hx missing
    have twice := removed_face_closed R d geometry arity allowed boundary _ missing
    have thrice := removed_face_closed R d geometry arity allowed boundary _ twice
    rw [exchanged_cube] at thrice
    exact hx thrice
  · intro hx missing
    exact hx (removed_face_closed R d geometry arity allowed boundary x missing)

/-- Actual face permutation on the retained original dart carrier. -/
def face : Perm {x : R.D // keep (n := n) R d x} :=
  (exchangedFace R d geometry arity allowed boundary).subtypePerm
    (fun x => (keep_face_iff R d geometry arity allowed boundary x).symm)

theorem face_cube (x : {x : R.D // keep (n := n) R d x}) :
    face R d geometry arity allowed boundary
      (face R d geometry arity allowed boundary (face R d geometry arity allowed boundary x)) = x := by
  apply Subtype.ext
  exact exchanged_cube R d geometry arity allowed boundary x.val


theorem alpha_chart (p : Position n) : R.alpha (chart R d p) = chart R d (reversePosition p) := by
  obtain ⟨a,i⟩ := p
  fin_cases a <;> simp [chart,reversePosition,reverse,back,R.alpha_involutive]

include allowed in
theorem removed_alpha_closed (x : R.D) (hx : x ∈ removed (n := n) R d) :
    R.alpha x ∈ removed (n := n) R d := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  rw [alpha_chart]
  exact Finset.mem_image.mpr ⟨_,erased_reverse allowed p hp,rfl⟩

include allowed in
theorem keep_alpha_closed (x : R.D) (hx : keep (n := n) R d x) : keep (n := n) R d (R.alpha x) := by
  intro missing
  have h := removed_alpha_closed R d allowed _ missing
  rw [R.alpha_involutive] at h
  exact hx h

include geometry arity allowed boundary in
theorem keep_chart_iff (p : Position n) : keep (n := n) R d (chart R d p) ↔ p ∉ erasedPositions := by
  unfold keep removed
  simp only [Finset.mem_image, (chart_injective R d geometry arity allowed boundary).eq_iff,
    exists_eq_right]

/-- An unchanged rim dart witnesses nonemptiness of the actual carrier. -/
def outer : {x : R.D // keep (n := n) R d x} :=
  ⟨chart R d (2,0),(keep_chart_iff R d geometry arity allowed boundary (2,0)).mpr (by simp [erasedPositions])⟩

/-- Native edge reversal on exactly the original retained darts. -/
def edge : Perm {x : R.D // keep (n := n) R d x} :=
  EulerianDartDeletion.edge R (keep (n := n) R d) (keep_alpha_closed R d allowed)

/-- The new vertex rotation is determined by the computed face and edge
permutations, not by an asserted quotient adjacency matrix. -/
def rotationPerm : Perm {x : R.D // keep (n := n) R d x} :=
  face R d geometry arity allowed boundary * edge R d allowed

include geometry arity allowed boundary in
theorem dart_count : Fintype.card {x : R.D // keep (n := n) R d x} + 6 = Fintype.card R.D := by
  have count : Fintype.card {x : R.D // keep (n := n) R d x} = (removed (n := n) R d)ᶜ.card :=
    Fintype.card_of_subtype (removed (n := n) R d)ᶜ (fun x => by simp [keep])
  have total := Finset.card_compl_add_card (removed (n := n) R d)
  rw [← count,removed_card R d geometry arity allowed boundary] at total
  exact total

end
end FourColor.FanHoleStar
