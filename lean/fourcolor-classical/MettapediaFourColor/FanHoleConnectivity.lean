import MettapediaFourColor.FanHoleNative

/-!
# Connectivity and retained exterior edges of a fan filling

Each old edge either contracts to the root or has a retained representative
with the same projected endpoints. Whole paths therefore transport to the
actual filled map. Every edge away from the deleted hub survives.
-/

namespace FourColor.FanHoleStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section

variable {n : ℕ} [NeZero n]

def Unrepresented (m : ℕ) [NeZero m] : Prop :=
  ∀ p ∈ erasedPositions (n := m),
    faceSwap p ∈ erasedPositions →
    reversePosition (faceSwap (reversePosition p)) ∈ erasedPositions →
    p = (0,0) ∨ p = (1,0)

private theorem fiveUnrepresented : Unrepresented 5 := by
  unfold Unrepresented
  decide +kernel
private theorem sixUnrepresented : Unrepresented 6 := by
  unfold Unrepresented
  decide +kernel

theorem unrepresented_positions (allowed : n = 5 ∨ n = 6) : Unrepresented n := by
  rcases allowed with rfl | rfl
  · exact fiveUnrepresented
  · exact sixUnrepresented

attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

theorem label_retained (v : FillVertex R d) : label (n := n) R d v.val = v.val := by
  by_cases hit : Identified (n := n) R d v.val
  · rcases hit with hub | first
    · exact False.elim (v.property hub)
    · rw [first,label_first]
  · simp only [label,ite_eq_right hit]

theorem vertexLabel_surjective :
    Function.Surjective (vertexLabel (n := n) R d) := by
  intro v
  exact ⟨v.val,Subtype.ext (label_retained R d v)⟩

theorem filled_vertex_count : Fintype.card (FillVertex R d) + 1 = Fintype.card V := by
  have count : Fintype.card (FillVertex R d) = ({R.vertOf d} : Finset V)ᶜ.card :=
    Fintype.card_of_subtype _ (fun v => by simp)
  have total := Finset.card_compl_add_card ({R.vertOf d} : Finset V)
  rw [← count,Finset.card_singleton] at total
  exact total

variable (geometry : Geometry R) (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))

include geometry arity allowed boundary

theorem dart_edge_or_equal (x : R.D) :
    vertexLabel (n := n) R d (R.vertOf x) = vertexLabel (n := n) R d (R.vertOf (R.alpha x)) ∨
    (rotationPrimalGraph (filled R d geometry arity allowed boundary)).Adj
      (vertexLabel (n := n) R d (R.vertOf x)) (vertexLabel (n := n) R d (R.vertOf (R.alpha x))) := by
  by_cases kept : keep (n := n) R d x
  · exact Or.inr ⟨⟨x,kept⟩,rfl,rfl⟩
  by_cases front : keep (n := n) R d (surgerySwap R d geometry arity allowed boundary x)
  · apply Or.inr
    exact ⟨⟨_,front⟩,Subtype.ext (swap_source R d geometry arity allowed boundary x),
      Subtype.ext (swap_target R d geometry arity allowed boundary x)⟩
  by_cases rear : keep (n := n) R d (R.alpha (surgerySwap R d geometry arity allowed boundary (R.alpha x)))
  · apply Or.inr
    refine ⟨⟨_,rear⟩,Subtype.ext ?_,Subtype.ext ?_⟩
    · change label (n := n) R d (R.vertOf (R.alpha (surgerySwap R d geometry arity allowed boundary (R.alpha x)))) = _
      rw [swap_target,R.alpha_involutive]
      rfl
    · change label (n := n) R d (R.vertOf (R.alpha (R.alpha
        (surgerySwap R d geometry arity allowed boundary (R.alpha x))))) = _
      rw [R.alpha_involutive,swap_source]
      rfl
  have missing : x ∈ removed (n := n) R d := by simpa only [keep,not_not] using kept
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp missing
  rw [surgerySwap_chart] at front
  rw [alpha_chart,surgerySwap_chart,alpha_chart] at rear
  have hfront : faceSwap p ∈ erasedPositions := by
    by_contra absent
    exact front ((keep_chart_iff R d geometry arity allowed boundary _).mpr absent)
  have hrear : reversePosition (faceSwap (reversePosition p)) ∈ erasedPositions := by
    by_contra absent
    exact rear ((keep_chart_iff R d geometry arity allowed boundary _).mpr absent)
  have contracted : label (n := n) R d (R.vertOf (chart R d p)) =
      label (n := n) R d (R.vertOf (R.alpha (chart R d p))) := by
    rcases unrepresented_positions allowed p hp hfront hrear with rfl | rfl
    · change label (n := n) R d (R.vertOf d) = label (n := n) R d (neighbour (n := n) R d 0)
      simp only [label_hub,label_first]
    · change label (n := n) R d (neighbour (n := n) R d 0) = label (n := n) R d (R.vertOf (R.alpha (R.alpha (spoke R d 0))))
      rw [R.alpha_involutive,spoke_source,label_first,label_hub]
  have same : vertexLabel (n := n) R d (R.vertOf (chart R d p)) =
      vertexLabel (n := n) R d (R.vertOf (R.alpha (chart R d p))) := Subtype.ext contracted
  exact Or.inl same

theorem dart_projected (x : R.D) :
    (rotationPrimalGraph (filled R d geometry arity allowed boundary)).Reachable
      (vertexLabel (n := n) R d (R.vertOf x)) (vertexLabel (n := n) R d (R.vertOf (R.alpha x))) := by
  rcases dart_edge_or_equal R d geometry arity allowed boundary x with same | edge
  · rw [same]
  · exact edge.reachable

theorem edge_preserved_away {u v : V}
    (hu : u ≠ R.vertOf d) (hv : v ≠ R.vertOf d) (adjacent : (rotationPrimalGraph R).Adj u v) :
    (rotationPrimalGraph (filled R d geometry arity allowed boundary)).Adj
      (vertexLabel (n := n) R d u) (vertexLabel (n := n) R d v) := by
  obtain ⟨x,src,dst⟩ := adjacent
  have old : (rotationPrimalGraph R).Adj u v := ⟨x,src,dst⟩
  rcases dart_edge_or_equal R d geometry arity allowed boundary x with same | retained
  · rw [src,dst] at same
    rcases equal_labels R d (congrArg Subtype.val same) with equal | both
    · exact False.elim (old.ne equal)
    · exact False.elim (old.ne ((both.1.resolve_left hu).trans (both.2.resolve_left hv).symm))
  · simpa only [src,dst] using retained

theorem connected_filled :
    (rotationPrimalGraph (filled R d geometry arity allowed boundary)).Connected := by
  let : Nonempty (FillVertex R d) := ⟨vertexLabel (n := n) R d (R.vertOf d)⟩
  constructor
  intro u v
  obtain ⟨a,rfl⟩ := vertexLabel_surjective (n := n) R d u
  obtain ⟨b,rfl⟩ := vertexLabel_surjective (n := n) R d v
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (geometry.connected a b)
  induction path with
  | refl => exact .rfl
  | tail _ edge ih =>
    obtain ⟨x,rfl,rfl⟩ := edge
    exact ih.trans (dart_projected R d geometry arity allowed boundary x)

end
end FourColor.FanHoleStar
