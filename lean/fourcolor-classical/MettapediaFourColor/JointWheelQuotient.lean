import MettapediaFourColor.MatchedWheelOccurrence
import MettapediaFourColor.QuotientDartGeometry

/-!
# One quotient for geometrically separated wheel occurrences

The contracted fibres are the actual connected wheel clusters. Their
complete supports are pairwise disjoint. All remaining vertices are
singletons. This is a simultaneous quotient of the original graph, with
no intervening graph and no independently selected colouring witnesses.
-/

namespace FourColor.JointWheelQuotient

open SimpleGraph MatchedWheelOccurrence

universe u v

noncomputable section

variable {V : Type u} {I : Type v} {G : SimpleGraph V} (P : I → Data G)

def Separated : Prop := ∀ i j, i ≠ j → Disjoint (P i).support (P j).support

variable (separated : Separated P)

include separated

theorem index_eq_of_support {i j : I} {x : V}
    (left : x ∈ (P i).support) (right : x ∈ (P j).support) : i = j := by
  by_contra different
  exact Set.disjoint_left.mp (separated i j different) left right

theorem index_eq_of_cluster {i j : I} {x : V}
    (left : x ∈ (P i).cluster) (right : x ∈ (P j).cluster) : i = j :=
  index_eq_of_support P separated
    ((P i).cluster_subset_support left) ((P j).cluster_subset_support right)

def same (x y : V) : Prop := x = y ∨ ∃ i, x ∈ (P i).cluster ∧ y ∈ (P i).cluster

def setoid : Setoid V where
  r := same P
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (eq | ⟨i, hx, hy⟩)
      · exact Or.inl eq.symm
      · exact Or.inr ⟨i, hy, hx⟩
    · rintro x y z (rfl | ⟨i, hx, hy⟩) next
      · exact next
      · rcases next with rfl | ⟨j, hy', hz⟩
        · exact Or.inr ⟨i, hx, hy⟩
        · have equal := index_eq_of_cluster P separated hy hy'
          subst j
          exact Or.inr ⟨i, hx, hz⟩

abbrev Vertex := Quotient (setoid P separated)

def quotient (x : V) : Vertex P separated := Quotient.mk _ x

def source : SimpleGraph (Vertex P separated) := G.map (quotient P separated)

theorem quotient_eq {x y : V} : quotient P separated x = quotient P separated y ↔
    x = y ∨ ∃ i, x ∈ (P i).cluster ∧ y ∈ (P i).cluster := by
  constructor
  · exact Quotient.exact
  · intro related
    exact Quotient.sound (s := setoid P separated) related

theorem quotient_surjective : Function.Surjective (quotient P separated) :=
  Quotient.mk_surjective

theorem quotient_eq_hub_iff (i : I) (x : V) :
    quotient P separated x = quotient P separated (P i).hub ↔ x ∈ (P i).cluster := by
  constructor
  · intro eq
    rcases (quotient_eq P separated).mp eq with rfl | ⟨j, hx, hh⟩
    · exact (P i).hub_mem_cluster
    · have equal := index_eq_of_cluster P separated hh (P i).hub_mem_cluster
      subst j
      exact hx
  · intro hx
    exact (quotient_eq P separated).mpr (Or.inr ⟨i, hx, (P i).hub_mem_cluster⟩)

theorem quotient_petal (i : I) (j : Fin ((P i).n + 2)) :
    quotient P separated ((P i).petal j) = quotient P separated (P i).hub :=
  (quotient_eq_hub_iff P separated i _).mpr ((P i).petal_mem_cluster j)

theorem quotient_hat (i : I) {x : V} (hat : x ∈ (P i).hats) :
    quotient P separated x = quotient P separated (P i).hub :=
  (quotient_eq_hub_iff P separated i x).mpr ((P i).hat_mem_cluster hat)

theorem quotient_free_ne_hub (i : I) (j : Fin ((P i).n + 2)) :
    quotient P separated ((P i).free j) ≠ quotient P separated (P i).hub := by
  intro same
  exact (P i).free_not_cluster j ((quotient_eq_hub_iff P separated i _).mp same)

/-- An exterior vertex not belonging to a contracted cluster retains its
own singleton fibre in the joint quotient. -/
theorem singleton_fibre {x y : V} (outside : ∀ i, x ∉ (P i).cluster)
    (same : quotient P separated x = quotient P separated y) : x = y := by
  rcases (quotient_eq P separated).mp same with eq | ⟨i, hx, _⟩
  · exact eq
  · exact (outside i hx).elim

abbrev PetalIndex := Σ i : I, Fin ((P i).n + 2)

def petalVertex (index : PetalIndex P) : V := (P index.1).petal index.2

theorem petalVertex_injective : Function.Injective (petalVertex P) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ same
  have right : (P i).petal a ∈ (P j).cluster := by
    rw [show (P i).petal a = (P j).petal b from same]
    exact (P j).petal_mem_cluster b
  have equal := index_eq_of_cluster P separated ((P i).petal_mem_cluster a) right
  subst j
  exact congrArg (Sigma.mk i) ((P i).petal_injective same)

/-- Disjoint supports protect every unmodified hub, hat and free vertex
from being recoloured as a petal of another occurrence. -/
theorem not_other_petal (i : I) {x : V} (member : x ∈ (P i).support)
    (own : ∀ j, x ≠ (P i).petal j) :
    ∀ j k, x ≠ (P j).petal k := by
  intro j k same
  have other : x ∈ (P j).support := by
    rw [same]
    exact (P j).cluster_subset_support ((P j).petal_mem_cluster k)
  have equal := index_eq_of_support P separated member other
  subst j
  exact own k same

/-- A nonempty batch identifies an actual hub edge, so the retained dart
set is strictly smaller. This uses no noncolourability premise. -/
theorem strict_darts [Finite V] (i : I) :
    Nat.card {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d} <
      Nat.card G.Dart := by
  let edge : G.Dart := ⟨((P i).hub, (P i).petal 0),
    ((P i).hub_adj _).mpr ⟨0, rfl⟩⟩
  exact QuotientDartGeometry.strict_darts (quotient P separated) edge
    (quotient_petal P separated i 0).symm

end
end FourColor.JointWheelQuotient
