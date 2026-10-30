import MettapediaFourColor.EulerianFourStar
import Mathlib.GroupTheory.Perm.ViaEmbedding
import MettapediaFourColor.EulerianDartDeletion

/-!
# Triangular face transport for the four-valent fold

Four transpositions replace the exterior rim darts by the retained spoke
darts. Conjugation preserves every facial period. The twelve erased darts
are a union of four complete triangular cycles; restricting to the surviving
darts therefore preserves triangularity without an exterior-size bound.
-/

namespace FourColor.EulerianFourStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry

noncomputable section

abbrev Position := Fin 4 × Fin 4

/-- The same four transpositions apply in every surrounding map. -/
def faceSwap : Perm Position :=
  swap (3,0) (1,3) * swap (3,1) (0,1) * swap (3,2) (1,1) * swap (3,3) (0,3)

theorem faceSwap_involutive : Function.Involutive faceSwap := by
  change ∀ p : Position, faceSwap (faceSwap p) = p
  decide +kernel

def erasedPositions : Finset Position :=
  Finset.univ.filter fun p => p.1 = 2 ∨ p.1 = 3 ∨ p.2.val % 2 = 0

theorem erasedPositions_card : erasedPositions.card = 12 := by decide +kernel

/-- Facial successors on spokes, reversed spokes and the inner rim. The
last case is unused: the exterior successor is deliberately unrestricted. -/
def innerFace (p : Position) : Position :=
  if p.1 = 0 then (2,p.2) else if p.1 = 1 then (0,p.2+1) else (1,p.2-1)

theorem erased_inner : ∀ p ∈ erasedPositions, (faceSwap p).1 ≠ 3 := by decide +kernel

theorem erased_face : ∀ p ∈ erasedPositions,
    faceSwap (innerFace (faceSwap p)) ∈ erasedPositions := by decide +kernel

def reversePosition (p : Position) : Position := (![1,0,3,2] p.1,p.2)

theorem erased_reverse : ∀ p ∈ erasedPositions, reversePosition p ∈ erasedPositions := by
  decide +kernel

attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 4 ≤ degree R v)

def chartEmbedding : Position ↪ R.D := ⟨chart R d,chart_injective R d geometry four minimum⟩

def surgerySwap : Perm R.D := faceSwap.viaEmbedding (chartEmbedding R d geometry four minimum)

theorem surgerySwap_chart (p : Position) :
    surgerySwap R d geometry four minimum (chart R d p) = chart R d (faceSwap p) :=
  Perm.viaEmbedding_apply _ _ p

theorem surgerySwap_involutive : Function.Involutive (surgerySwap R d geometry four minimum) := by
  intro x
  by_cases hit : x ∈ Set.range (chart R d)
  · obtain ⟨p,rfl⟩ := hit
    rw [surgerySwap_chart,surgerySwap_chart,faceSwap_involutive]
  · have fixed : surgerySwap R d geometry four minimum x = x :=
      Perm.viaEmbedding_apply_of_notMem _ _ _ hit
    rw [fixed,fixed]

def removed : Finset R.D := erasedPositions.image (chart R d)

def keep (x : R.D) : Prop := x ∉ removed R d

include geometry four minimum in
theorem removed_card : (removed R d).card = 12 := by
  rw [removed,Finset.card_image_of_injective _ (chart_injective R d geometry four minimum),
    erasedPositions_card]

include geometry four in
theorem face_chart (p : Position) (inner : p.1 ≠ 3) :
    R.phi (chart R d p) = chart R d (innerFace p) := by
  obtain ⟨a,i⟩ := p
  fin_cases a
  · rfl
  · exact face_reverse R d geometry four i
  · exact face_rim R d geometry four i
  · exact False.elim (inner rfl)

def exchangedFace : Perm R.D :=
  surgerySwap R d geometry four minimum * R.phi * surgerySwap R d geometry four minimum

theorem exchanged_cube (x : R.D) :
    exchangedFace R d geometry four minimum
      (exchangedFace R d geometry four minimum
        (exchangedFace R d geometry four minimum x)) = x := by
  have cancel : ∀ x, surgerySwap R d geometry four minimum
    (surgerySwap R d geometry four minimum x) = x :=
      surgerySwap_involutive R d geometry four minimum
  simp only [exchangedFace,Perm.mul_apply,cancel,triangular R geometry]

theorem removed_face_closed (x : R.D) (hx : x ∈ removed R d) :
    exchangedFace R d geometry four minimum x ∈ removed R d := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  simp only [exchangedFace,Perm.mul_apply,surgerySwap_chart]
  rw [face_chart R d geometry four _ (erased_inner p hp),surgerySwap_chart]
  exact Finset.mem_image.mpr ⟨_,erased_face p hp,rfl⟩

theorem keep_face_iff (x : R.D) : keep R d x ↔
    keep R d (exchangedFace R d geometry four minimum x) := by
  constructor
  · intro hx missing
    have twice := removed_face_closed R d geometry four minimum _ missing
    have thrice := removed_face_closed R d geometry four minimum _ twice
    rw [exchanged_cube] at thrice
    exact hx thrice
  · intro hx missing
    exact hx (removed_face_closed R d geometry four minimum x missing)

/-- Actual face permutation on the retained original dart carrier. -/
def face : Perm {x : R.D // keep R d x} :=
  (exchangedFace R d geometry four minimum).subtypePerm
    (fun x => (keep_face_iff R d geometry four minimum x).symm)

theorem face_cube (x : {x : R.D // keep R d x}) :
    face R d geometry four minimum
      (face R d geometry four minimum (face R d geometry four minimum x)) = x := by
  apply Subtype.ext
  exact exchanged_cube R d geometry four minimum x.val


theorem alpha_chart (p : Position) : R.alpha (chart R d p) = chart R d (reversePosition p) := by
  obtain ⟨a,i⟩ := p
  fin_cases a <;> simp [chart,reversePosition,reverse,back,R.alpha_involutive]

theorem removed_alpha_closed (x : R.D) (hx : x ∈ removed R d) :
    R.alpha x ∈ removed R d := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  rw [alpha_chart]
  exact Finset.mem_image.mpr ⟨_,erased_reverse p hp,rfl⟩

theorem keep_alpha_closed (x : R.D) (hx : keep R d x) : keep R d (R.alpha x) := by
  intro missing
  have h := removed_alpha_closed R d _ missing
  rw [R.alpha_involutive] at h
  exact hx h

include geometry four minimum in
theorem keep_chart_iff (p : Position) : keep R d (chart R d p) ↔ p ∉ erasedPositions := by
  unfold keep removed
  simp only [Finset.mem_image, (chart_injective R d geometry four minimum).eq_iff,
    exists_eq_right]

/-- The chosen odd spoke survives, so the actual carrier is nonempty. -/
def outer : {x : R.D // keep R d x} :=
  ⟨chart R d (0,1),(keep_chart_iff R d geometry four minimum (0,1)).mpr (by decide +kernel)⟩

/-- Native edge reversal on exactly the original retained darts. -/
def edge : Perm {x : R.D // keep R d x} :=
  EulerianDartDeletion.edge R (keep R d) (keep_alpha_closed R d)

/-- The new vertex rotation is determined by the computed face and edge
permutations, not by an asserted quotient adjacency matrix. -/
def rotationPerm : Perm {x : R.D // keep R d x} :=
  face R d geometry four minimum * edge R d

include geometry four minimum in
theorem dart_count : Fintype.card {x : R.D // keep R d x} + 12 = Fintype.card R.D := by
  have count : Fintype.card {x : R.D // keep R d x} = (removed R d)ᶜ.card :=
    Fintype.card_of_subtype (removed R d)ᶜ (fun x => by simp [keep])
  have total := Finset.card_compl_add_card (removed R d)
  rw [← count,removed_card R d geometry four minimum] at total
  exact total

end
end FourColor.EulerianFourStar
