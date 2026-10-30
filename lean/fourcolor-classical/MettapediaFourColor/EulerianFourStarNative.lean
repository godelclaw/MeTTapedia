import MettapediaFourColor.EulerianFourStarLabels

/-!
# The loopless native rotation of a four-valent fold

The retained darts and edges are original occurrences. The actual vertex
carrier removes the hub and the third neighbour, identifying both with the
first neighbour. The geometric nonadjacency guard prevents new loops.
Parallel edges remain separate throughout.
-/

namespace FourColor.EulerianFourStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)

include geometry four

theorem spoke_fibre : Finset.univ.image (spoke R d) = R.dartsAt (R.vertOf d) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    simp [RotationSystem.dartsAt,spoke_source R d]
  · rw [Finset.card_image_of_injective _ (spoke_injective R d geometry four)]
    change degree R (R.vertOf d) ≤ Fintype.card (Fin 4)
    simp [four]

theorem hub_dart (x : R.D) (source : R.vertOf x = R.vertOf d) :
    ∃ i : Fin 4, spoke R d i = x := by
  have member : x ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt,source]
  rw [← spoke_fibre R d geometry four] at member
  obtain ⟨i,_,same⟩ := Finset.mem_image.mp member
  exact ⟨i,same⟩

theorem odd_neighbour_not_identified (i : Fin 4) (odd : i = 1 ∨ i = 3) :
    ¬ Identified R d (neighbour R d i) := by
  have c0 := consecutive_distinct R d geometry four 0
  have c1 := consecutive_distinct R d geometry four 1
  have c2 := consecutive_distinct R d geometry four 2
  have c3 := consecutive_distinct R d geometry four 3
  change neighbour R d 0 ≠ neighbour R d 3 at c0
  change neighbour R d 1 ≠ neighbour R d 0 at c1
  change neighbour R d 2 ≠ neighbour R d 1 at c2
  change neighbour R d 3 ≠ neighbour R d 2 at c3
  rcases odd with rfl | rfl
  · exact fun h => h.elim (neighbour_away R d 1) (fun h => h.elim c1 (fun e => c2 e.symm))
  · exact fun h => h.elim (neighbour_away R d 3) (fun h => h.elim (fun e => c0 e.symm) c3)

variable (minimum : ∀ v, 4 ≤ degree R v)
include minimum

theorem retained_hub_target (x : R.D) (retained : keep R d x)
    (source : R.vertOf x = R.vertOf d) :
    ¬ Identified R d (R.vertOf (R.alpha x)) := by
  obtain ⟨i,rfl⟩ := hub_dart R d geometry four x source
  have allowed := (keep_chart_iff R d geometry four minimum (0,i)).mp retained
  have odd : i = 1 ∨ i = 3 := by
    fin_cases i
    · exact False.elim (allowed (by decide +kernel))
    · exact Or.inl rfl
    · exact False.elim (allowed (by decide +kernel))
    · exact Or.inr rfl
  exact odd_neighbour_not_identified R d geometry four i odd

theorem retained_loopless (legal : LegalPair R d) (x : R.D) (retained : keep R d x) :
    label R d (R.vertOf x) ≠ label R d (R.vertOf (R.alpha x)) := by
  intro same
  rcases equal_labels R d same with old | both
  · exact R.no_self_loops x old
  · obtain ⟨src,dst⟩ := both
    by_cases hub : R.vertOf x = R.vertOf d
    · exact retained_hub_target R d geometry four minimum x retained hub dst
    by_cases hub' : R.vertOf (R.alpha x) = R.vertOf d
    · have forbidden := retained_hub_target R d geometry four minimum (R.alpha x)
        (keep_alpha_closed R d x retained) hub'
      rw [R.alpha_involutive] at forbidden
      exact forbidden src
    have edge : (rotationPrimalGraph R).Adj (R.vertOf x) (R.vertOf (R.alpha x)) :=
      ⟨x,rfl,rfl⟩
    rcases src with src | src | src
    · exact hub src
    · rcases dst with dst | dst | dst
      · exact hub' dst
      · exact R.no_self_loops x (src.trans dst.symm)
      · exact legal.nonadjacent (src ▸ dst ▸ edge)
    · rcases dst with dst | dst | dst
      · exact hub' dst
      · exact legal.nonadjacent (src ▸ dst ▸ edge).symm
      · exact R.no_self_loops x (src.trans dst.symm)

abbrev FoldVertex := {v : V // v ≠ R.vertOf d ∧ v ≠ neighbour R d 2}
abbrev FoldEdge := EulerianDartDeletion.Edge R (keep R d)
abbrev FoldDart := {x : R.D // keep R d x}

omit geometry four minimum in
def vertexLabel (legal : LegalPair R d) (v : V) : FoldVertex R d :=
  ⟨label R d v,by
    by_cases h : Identified R d v
    · rw [(label_eq_first_iff R d v).mpr h]
      exact ⟨neighbour_away R d 0,legal.distinct⟩
    · simp only [label,ite_eq_right h]
      exact ⟨fun e => h (Or.inl e),fun e => h (Or.inr (Or.inr e))⟩⟩

/-- The exact quotient map on the actual retained dart carrier. -/
def reduced (legal : LegalPair R d) : RotationSystem (FoldVertex R d) (FoldEdge R d) where
  D := FoldDart R d
  edgeOf := EulerianDartDeletion.edgeLabel R (keep R d)
  vertOf x := vertexLabel R d legal (R.vertOf x.val)
  alpha := edge R d
  rho := rotationPerm R d geometry four minimum
  alpha_involutive x := Subtype.ext (R.alpha_involutive x.val)
  alpha_fixfree x same := R.alpha_fixfree x.val (congrArg Subtype.val same)
  edge_alpha x := Subtype.ext (R.edge_alpha x.val)
  edge_fiber_two e := by
    obtain ⟨x,hx,he⟩ := e.property
    let source : FoldDart R d := ⟨x,hx⟩
    have same : EulerianDartDeletion.edgeLabel R (keep R d) source = e := Subtype.ext he
    rw [← same,EulerianDartDeletion.edge_fibre R (keep R d) (keep_alpha_closed R d)]
    exact Finset.card_pair (fun h => R.alpha_fixfree x (congrArg Subtype.val h).symm)
  vert_rho x := Subtype.ext (rotation_label R d geometry four minimum x)
  outer := outer R d geometry four minimum
  no_self_loops x same := retained_loopless R d geometry four minimum legal x.val x.property
    (congrArg Subtype.val same)

theorem reduced_face (legal : LegalPair R d) (x : FoldDart R d) :
    (reduced R d geometry four minimum legal).phi x = face R d geometry four minimum x := by
  change face R d geometry four minimum (edge R d (edge R d x)) = _
  congr 1
  exact Subtype.ext (R.alpha_involutive x.val)

theorem reduced_face_cube (legal : LegalPair R d) (x : FoldDart R d) :
    (reduced R d geometry four minimum legal).phi
      ((reduced R d geometry four minimum legal).phi
        ((reduced R d geometry four minimum legal).phi x)) = x := by
  simp only [reduced_face,face_cube]
  rfl

theorem reduced_dart_count (legal : LegalPair R d) :
    Fintype.card (reduced R d geometry four minimum legal).D + 12 = Fintype.card R.D :=
  dart_count R d geometry four minimum

theorem reduced_strict_darts (legal : LegalPair R d) :
    Fintype.card (reduced R d geometry four minimum legal).D < Fintype.card R.D := by
  have count := reduced_dart_count R d geometry four minimum legal
  omega

end
end FourColor.EulerianFourStar
