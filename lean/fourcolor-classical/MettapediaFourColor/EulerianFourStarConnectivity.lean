import MettapediaFourColor.EulerianFourStarNative

/-!
# Edges and connectedness of the folded graph

Every old edge either contracts within the identified triple or has an
actual retained edge with exactly its quotient endpoints. This transports
whole paths and proves connectivity on the explicit quotient vertex set.
-/

namespace FourColor.EulerianFourStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section

theorem unrepresented_positions : ∀ p ∈ erasedPositions,
    faceSwap p ∈ erasedPositions →
    reversePosition (faceSwap (reversePosition p)) ∈ erasedPositions →
    p = (0,0) ∨ p = (1,0) ∨ p = (0,2) ∨ p = (1,2) := by decide +kernel

attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

theorem label_retained (v : FoldVertex R d) : label R d v.val = v.val := by
  by_cases hit : Identified R d v.val
  · rcases hit with hub | first | third
    · exact False.elim (v.property.1 hub)
    · rw [first,label_first]
    · exact False.elim (v.property.2 third)
  · simp only [label,ite_eq_right hit]

theorem vertexLabel_surjective (legal : LegalPair R d) :
    Function.Surjective (vertexLabel R d legal) := by
  intro v
  exact ⟨v.val,Subtype.ext (label_retained R d v)⟩

theorem folded_vertex_count : Fintype.card (FoldVertex R d) + 2 = Fintype.card V := by
  have distinct : R.vertOf d ≠ neighbour R d 2 := (neighbour_away R d 2).symm
  have count : Fintype.card (FoldVertex R d) = ({R.vertOf d,neighbour R d 2} : Finset V)ᶜ.card :=
    Fintype.card_of_subtype _ (fun v => by simp)
  have total := Finset.card_compl_add_card ({R.vertOf d,neighbour R d 2} : Finset V)
  rw [← count,Finset.card_pair distinct] at total
  exact total

variable (geometry : Geometry R) (four : degree R (R.vertOf d) = 4)
  (minimum : ∀ v, 3 ≤ degree R v)

include geometry four minimum

theorem dart_edge_or_equal (legal : LegalPair R d) (x : R.D) :
    vertexLabel R d legal (R.vertOf x) = vertexLabel R d legal (R.vertOf (R.alpha x)) ∨
    (rotationPrimalGraph (reduced R d geometry four minimum legal)).Adj
      (vertexLabel R d legal (R.vertOf x)) (vertexLabel R d legal (R.vertOf (R.alpha x))) := by
  by_cases kept : keep R d x
  · exact Or.inr ⟨⟨x,kept⟩,rfl,rfl⟩
  by_cases front : keep R d (surgerySwap R d geometry four minimum x)
  · apply Or.inr
    exact ⟨⟨_,front⟩,Subtype.ext (swap_source R d geometry four minimum x),
      Subtype.ext (swap_target R d geometry four minimum x)⟩
  by_cases rear : keep R d (R.alpha (surgerySwap R d geometry four minimum (R.alpha x)))
  · apply Or.inr
    refine ⟨⟨_,rear⟩,Subtype.ext ?_,Subtype.ext ?_⟩
    · change label R d (R.vertOf (R.alpha (surgerySwap R d geometry four minimum (R.alpha x)))) = _
      rw [swap_target,R.alpha_involutive]
      rfl
    · change label R d (R.vertOf (R.alpha (R.alpha
        (surgerySwap R d geometry four minimum (R.alpha x))))) = _
      rw [R.alpha_involutive,swap_source]
      rfl
  have missing : x ∈ removed R d := by simpa only [keep,not_not] using kept
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp missing
  rw [surgerySwap_chart] at front
  rw [alpha_chart,surgerySwap_chart,alpha_chart] at rear
  have hfront : faceSwap p ∈ erasedPositions := by
    by_contra absent
    exact front ((keep_chart_iff R d geometry four minimum _).mpr absent)
  have hrear : reversePosition (faceSwap (reversePosition p)) ∈ erasedPositions := by
    by_contra absent
    exact rear ((keep_chart_iff R d geometry four minimum _).mpr absent)
  have contracted : label R d (R.vertOf (chart R d p)) =
      label R d (R.vertOf (R.alpha (chart R d p))) := by
    rcases unrepresented_positions p hp hfront hrear with rfl | rfl | rfl | rfl
    · change label R d (R.vertOf d) = label R d (neighbour R d 0)
      simp only [label_hub,label_first]
    · change label R d (neighbour R d 0) = label R d (R.vertOf (R.alpha (R.alpha (spoke R d 0))))
      rw [R.alpha_involutive,spoke_source,label_first,label_hub]
    · change label R d (R.vertOf (spoke R d 2)) = label R d (neighbour R d 2)
      rw [spoke_source,label_hub,label_third]
    · change label R d (neighbour R d 2) = label R d (R.vertOf (R.alpha (R.alpha (spoke R d 2))))
      rw [R.alpha_involutive,spoke_source,label_third,label_hub]
  have same : vertexLabel R d legal (R.vertOf (chart R d p)) =
      vertexLabel R d legal (R.vertOf (R.alpha (chart R d p))) := Subtype.ext contracted
  exact Or.inl same

theorem dart_projected (legal : LegalPair R d) (x : R.D) :
    (rotationPrimalGraph (reduced R d geometry four minimum legal)).Reachable
      (vertexLabel R d legal (R.vertOf x)) (vertexLabel R d legal (R.vertOf (R.alpha x))) := by
  rcases dart_edge_or_equal R d geometry four minimum legal x with same | edge
  · rw [same]
  · exact edge.reachable

theorem edge_preserved_away (legal : LegalPair R d) {u v : V}
    (hu : u ≠ R.vertOf d) (hv : v ≠ R.vertOf d) (adjacent : (rotationPrimalGraph R).Adj u v) :
    (rotationPrimalGraph (reduced R d geometry four minimum legal)).Adj
      (vertexLabel R d legal u) (vertexLabel R d legal v) := by
  obtain ⟨x,src,dst⟩ := adjacent
  have edge : (rotationPrimalGraph R).Adj u v := ⟨x,src,dst⟩
  rcases dart_edge_or_equal R d geometry four minimum legal x with same | retained
  · rw [src,dst] at same
    rcases equal_labels R d (congrArg Subtype.val same) with equal | both
    · exact False.elim (edge.ne equal)
    · obtain ⟨a,b⟩ := both
      rcases a with a | a | a
      · exact False.elim (hu a)
      · rcases b with b | b | b
        · exact False.elim (hv b)
        · exact False.elim (edge.ne (a.trans b.symm))
        · exact False.elim (legal.nonadjacent (a ▸ b ▸ edge))
      · rcases b with b | b | b
        · exact False.elim (hv b)
        · exact False.elim (legal.nonadjacent (a ▸ b ▸ edge).symm)
        · exact False.elim (edge.ne (a.trans b.symm))
  · simpa only [src,dst] using retained

theorem connected_reduced (legal : LegalPair R d) :
    (rotationPrimalGraph (reduced R d geometry four minimum legal)).Connected := by
  let : Nonempty (FoldVertex R d) := ⟨vertexLabel R d legal (R.vertOf d)⟩
  constructor
  intro u v
  obtain ⟨a,rfl⟩ := vertexLabel_surjective R d legal u
  obtain ⟨b,rfl⟩ := vertexLabel_surjective R d legal v
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (geometry.connected a b)
  induction path with
  | refl => exact .rfl
  | tail _ edge ih =>
    obtain ⟨x,rfl,rfl⟩ := edge
    exact ih.trans (dart_projected R d geometry four minimum legal x)

end
end FourColor.EulerianFourStar
