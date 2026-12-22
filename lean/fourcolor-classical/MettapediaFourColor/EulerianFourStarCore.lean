import MettapediaFourColor.EulerianFourStar
import MettapediaFourColor.FourSpokeObstruction
import MettapediaFourColor.EmbeddedPermutationCore

/-!
# Literal core of two blocked opposite pairs

The core contains the four actual spokes and, when opposite neighbours
are distinct, an actual edge between them. Coincident neighbours are
retained as coincidences. Its vertex rotation is obtained by first return
to these darts, not imposed independently of the ambient embedding.
-/

namespace FourColor.EulerianFourStarCore

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry EulerianFourStar
open FourSpokeObstruction EmbeddedPermutationCore
open GoertzelV24MapEulerBound

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 10000

def prefixPosition (i : Fin 8) : Fin 4 × Fin 4 :=
  (⟨i.val / 4,by omega⟩,⟨i.val % 4,by omega⟩)

theorem prefix_injective : Function.Injective prefixPosition := by
  intro i j same
  have first := congrArg (fun p : Fin 4 × Fin 4 => p.1.val) same
  have second := congrArg (fun p : Fin 4 × Fin 4 => p.2.val) same
  simp only [prefixPosition] at first second
  apply Fin.ext
  omega

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)

def Connection (b : Bool) (i j : Fin 4) (edge : R.D) : Prop :=
  if b then R.vertOf edge = neighbour R d i ∧
    R.vertOf (R.alpha edge) = neighbour R d j else neighbour R d i = neighbour R d j

def raw (a b : R.D) (i : Fin 12) : R.D :=
  ![spoke R d 0,spoke R d 1,spoke R d 2,spoke R d 3,
    reverse R d 0,reverse R d 1,reverse R d 2,reverse R d 3,
    a,b,R.alpha a,R.alpha b] i

include geometry four in
theorem cross_neighbours (i j : Fin 4) (opposite : i.val % 2 ≠ j.val % 2) :
    neighbour R d i ≠ neighbour R d j := by
  have h0 := consecutive_distinct R d geometry four 0
  have h1 := consecutive_distinct R d geometry four 1
  have h2 := consecutive_distinct R d geometry four 2
  have h3 := consecutive_distinct R d geometry four 3
  change neighbour R d 0 ≠ neighbour R d 3 at h0
  change neighbour R d 1 ≠ neighbour R d 0 at h1
  change neighbour R d 2 ≠ neighbour R d 1 at h2
  change neighbour R d 3 ≠ neighbour R d 2 at h3
  fin_cases i <;> fin_cases j <;> norm_num at opposite
  all_goals first
    | exact h0
    | exact h1
    | exact h2
    | exact h3
    | exact Ne.symm h0
    | exact Ne.symm h1
    | exact Ne.symm h2
    | exact Ne.symm h3

section SourceTable
include geometry four
set_option maxHeartbeats 2000000 in
-- The fixed twelve-position chart is compared in all four coincidence cases.
/-- The source equality table includes both coincident-opposite cases.
It is a consequence of native triangular turns and actual edge endpoints. -/
theorem source_iff (b c : Bool) (a f : R.D)
    (zero : Connection R d b 0 2 a) (one : Connection R d c 1 3 f)
    (i j : Fin 12) (hi : active b c i) (hj : active b c j) :
    R.vertOf (raw R d a f i) = R.vertOf (raw R d a f j) ↔
      vertexCode b c i = vertexCode b c j := by
  have h0 := neighbour_away R d 0
  have h1 := neighbour_away R d 1
  have h2 := neighbour_away R d 2
  have h3 := neighbour_away R d 3
  have h01 := cross_neighbours R d geometry four 0 1 (by decide)
  have h03 := cross_neighbours R d geometry four 0 3 (by decide)
  have h21 := cross_neighbours R d geometry four 2 1 (by decide)
  have h23 := cross_neighbours R d geometry four 2 3 (by decide)
  have ha := R.no_self_loops a
  have hf := R.no_self_loops f
  have rs (i : Fin 4) : R.vertOf (reverse R d i) = neighbour R d i := rfl
  have h0r := Ne.symm h0
  have h1r := Ne.symm h1
  have h2r := Ne.symm h2
  have h3r := Ne.symm h3
  have h01r := Ne.symm h01
  have h03r := Ne.symm h03
  have h21r := Ne.symm h21
  have h23r := Ne.symm h23
  have har := Ne.symm ha
  have hfr := Ne.symm hf
  clear geometry four
  cases b <;> cases c <;>
    simp only [Connection,Bool.false_eq_true,ite_false,ite_true] at zero one
  all_goals try rcases zero with ⟨z0,z2⟩
  all_goals try rcases one with ⟨o1,o3⟩
  all_goals fin_cases i <;> fin_cases j <;>
    simp_all [active,raw,vertexCode,spoke_source]

end SourceTable

theorem raw_alpha (a f : R.D) (i : Fin 12) :
    R.alpha (raw R d a f i) = raw R d a f (FourSpokeObstruction.flip i) := by
  fin_cases i <;> simp [raw,FourSpokeObstruction.flip,reverse,R.alpha_involutive]

theorem raw_spoke (a f : R.D) (i : Fin 4) :
    raw R d a f ⟨i.val,by omega⟩ = spoke R d i := by
  fin_cases i <;> rfl

theorem raw_prefix (a f : R.D) (i : Fin 8) :
    raw R d a f ⟨i.val,by omega⟩ = chart R d (prefixPosition i) := by
  fin_cases i <;> rfl

include geometry four in
theorem raw_injective (minimum : ∀ v, 3 ≤ degree R v)
    (b c : Bool) (a f : R.D)
    (zero : Connection R d b 0 2 a) (one : Connection R d c 1 3 f) :
    Function.Injective (fun i : Index b c => raw R d a f i.val) := by
  intro i j same
  have sources := (source_iff R d geometry four b c a f zero one i.val j.val i.2 j.2).mp
    (congrArg R.vertOf same)
  have reversed := congrArg R.alpha same
  rw [raw_alpha,raw_alpha] at reversed
  have targets := (source_iff R d geometry four b c a f zero one _ _
    (flip_active b c i.val i.2) (flip_active b c j.val j.2)).mp
      (congrArg R.vertOf reversed)
  rcases endpoints_determine b c i.val j.val i.2 j.2 sources targets with eq | ⟨hi,hj⟩
  · exact Subtype.ext eq
  · let i' : Fin 8 := ⟨i.val.val,hi⟩
    let j' : Fin 8 := ⟨j.val.val,hj⟩
    have eq : chart R d (prefixPosition i') = chart R d (prefixPosition j') :=
      (raw_prefix R d a f i').symm.trans (same.trans (raw_prefix R d a f j'))
    have indices := prefix_injective (chart_injective R d geometry four minimum eq)
    apply Subtype.ext
    exact Fin.ext (congrArg (fun k : Fin 8 => k.val) indices)

def embedding (minimum : ∀ v, 3 ≤ degree R v) (b c : Bool) (a f : R.D)
    (zero : Connection R d b 0 2 a) (one : Connection R d c 1 3 f) : Index b c ↪ R.D :=
  ⟨fun i => raw R d a f i.val,raw_injective R d geometry four minimum b c a f zero one⟩

set_option maxHeartbeats 800000 in
theorem embedding_edges (minimum : ∀ v, 3 ≤ degree R v) (b c : Bool) (a f : R.D)
    (zero : Connection R d b 0 2 a) (one : Connection R d c 1 3 f) (i : Index b c) :
    R.alpha (embedding R d geometry four minimum b c a f zero one i) =
      embedding R d geometry four minimum b c a f zero one (swapProduct (edgesIndex b c) i) := by
  change R.alpha (raw R d a f i.val) = raw R d a f (swapProduct (edgesIndex b c) i).val
  exact (raw_alpha R d a f i.val).trans (congrArg (raw R d a f) (edgesIndex_flip b c i).symm)

theorem embedding_rotation (minimum : ∀ v, 3 ≤ degree R v) (b c : Bool) (a f : R.D)
    (zero : Connection R d b 0 2 a) (one : Connection R d c 1 3 f) :
    returnCode R.rho (embedding R d geometry four minimum b c a f zero one) = turnIndex b c := by
  let e := embedding R d geometry four minimum b c a f zero one
  apply Equiv.ext
  intro i
  by_cases hub : i.val.val < 4
  · apply returnCode_step R.rho e i (turnIndex b c i)
    change R.rho (raw R d a f i.val) = raw R d a f (turn b c i.val)
    let j : Fin 4 := ⟨i.val.val,hub⟩
    change R.rho (raw R d a f ⟨j.val,by omega⟩) =
      raw R d a f (turn b c ⟨j.val,by omega⟩)
    rw [turn_base,raw_spoke,raw_spoke]
    exact rotate R d geometry four j
  · have outer : 4 ≤ i.val.val := by omega
    have table := two_marks b c i.val i.2 outer
    apply returnCode_two R.rho e i (turnIndex b c i)
    · intro eq
      exact table.1 (congrArg Subtype.val eq).symm
    · apply geometry.cyclic
      apply (source_iff R d geometry four b c a f zero one _ _ i.2
        (turn_preserves b c i.val |>.mpr i.2)).mpr
      exact ((table.2 _ (turn_preserves b c i.val |>.mpr i.2)).mpr (Or.inr rfl)).symm
    · intro k same
      have vertices := GoertzelV24StellarRotationSystem.vertOf_eq_of_rho_sameCycle R same
      have codes := (source_iff R d geometry four b c a f zero one _ _ i.2 k.2).mp vertices
      rcases (table.2 k.val k.2).mp codes.symm with first | last
      · exact Or.inl (Subtype.ext first)
      · exact Or.inr (Subtype.ext last)

theorem embedded_planar (minimum : ∀ v, 3 ≤ degree R v) (b c : Bool) (a f : R.D)
    (zero : Connection R d b 0 2 a) (one : Connection R d c 1 3 f) :
    PlanarMapBoundaryRestriction.PlaneEdges R.rho
      (mapEdges (embedding R d geometry four minimum b c a f zero one) (edgesIndex b c)) :=
  EulerianSpherePlanarity.embedded R geometry _ _
    (embedding_edges R d geometry four minimum b c a f zero one)
    (edgesIndex_count b c) (edgesIndex_distinct b c)

end
end FourColor.EulerianFourStarCore
