import MettapediaFourColor.CoreWheelEntry

/-!
# Distinct original vertices in the retained wheel and its free attachments

Owned boundary positions make the free attachments injective. The hub,
petals, hats and free attachments consequently form one literal footprint
of size one plus three times the hub degree. Each footprint vertex has
two distinct neighbours in the retained cluster.
-/
namespace FourColor.CoreWheelFootprint

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EvenWheelBoundaryReading (Index Port)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "hat" => CoreWheelEntry.hat rotation geometry d degree profile

def freePort (i : Index n) : Port rotation d (n := n) :=
  ⟨i,⟨⟨4,by rw [profile]; omega⟩,(show 3 ≤ 4 by omega),
    (show 4+1 < G.degree (EvenWheelBoundaryReading.petal rotation d i) by rw [profile]; omega)⟩⟩

omit [DecidableEq V] in
theorem free_injective : Function.Injective (P).free := by
  intro i j same
  have atPort (i : Index n) : EvenWheelBoundaryReading.boundary rotation d geometry.cyclic
      degree geometry.triangular (freePort rotation d profile i) = (P).free i := by
    rw [CoreWheelEntry.free_value]
    rfl
  have equal := EvenWheelBoundaryReading.boundary_injective rotation d geometry.cyclic degree
    geometry.triangular geometry.triangle_facial geometry.four_cycle_chord
    ((atPort i).trans (same.trans (atPort j).symm))
  exact congrArg Sigma.fst equal

omit [DecidableEq V] in
theorem hat_injective : Function.Injective hat :=
  WheelHatReading.hat_injective rotation d geometry.cyclic degree geometry.triangular
    (EvenWheelAttachmentReading.room rotation d ∅ (CoreWheelEntry.empty_profile rotation d profile))
    geometry.triangle_facial geometry.four_cycle_chord

def rigid : Finset V := insert (P).hub
  ((Finset.univ.image (P).petal) ∪ Finset.univ.image hat)

def footprint : Finset V := rigid rotation geometry d degree profile even ∪
  Finset.univ.image (P).free

theorem rigid_in_cluster (v : V)
    (member : v ∈ rigid rotation geometry d degree profile even) : v ∈ (P).cluster := by
  rcases Finset.mem_insert.mp member with rfl | rest
  · exact (P).hub_mem_cluster
  rcases Finset.mem_union.mp rest with petal | onHat
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp petal
    exact (P).petal_mem_cluster i
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp onHat
    exact (P).hat_mem_cluster (CoreWheelEntry.hat_member rotation geometry d degree profile even i)

theorem rigid_card : (rigid rotation geometry d degree profile even).card = 1+2*(n+5) := by
  have disjoint : Disjoint (Finset.univ.image (P).petal) (Finset.univ.image hat) := by
    apply Finset.disjoint_left.mpr
    intro v first last
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp first
    obtain ⟨j,_,same⟩ := Finset.mem_image.mp last
    exact (P).hat_ne_petal _
      (CoreWheelEntry.hat_member rotation geometry d degree profile even j) i same
  have off : (P).hub ∉ (Finset.univ.image (P).petal) ∪ Finset.univ.image hat := by
    intro member
    rcases Finset.mem_union.mp member with petal | onHat
    · obtain ⟨i,_,same⟩ := Finset.mem_image.mp petal
      exact (P).hub_ne_petal i same.symm
    · obtain ⟨i,_,same⟩ := Finset.mem_image.mp onHat
      exact (P).hat_ne_hub _
        (CoreWheelEntry.hat_member rotation geometry d degree profile even i) same
  simp only [rigid,Finset.card_insert_of_notMem off,Finset.card_union_of_disjoint disjoint,
    Finset.card_image_of_injective _ (P).petal_injective,
    Finset.card_image_of_injective _ (hat_injective rotation geometry d degree profile),
    Finset.card_univ,Fintype.card_fin]
  have arity : (P).n = n+3 := rfl
  rw [arity]
  omega

theorem footprint_card : (footprint rotation geometry d degree profile even).card =
    1+3*(n+5) := by
  have disjoint : Disjoint (rigid rotation geometry d degree profile even)
      (Finset.univ.image (P).free) := by
    apply Finset.disjoint_left.mpr
    intro v first last
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp last
    exact (P).free_not_cluster i (rigid_in_cluster rotation geometry d degree profile even _ first)
  rw [footprint,Finset.card_union_of_disjoint disjoint,rigid_card,
    Finset.card_image_of_injective _ (free_injective rotation geometry d degree profile even)]
  simp only [Finset.card_univ,Fintype.card_fin]
  have arity : (P).n = n+3 := rfl
  rw [arity]
  omega

theorem two_contacts (v : V) (member : v ∈ footprint rotation geometry d degree profile even) :
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ a ∈ (P).cluster ∧ b ∈ (P).cluster := by
  rcases Finset.mem_union.mp member with rigid | free
  · rcases Finset.mem_insert.mp rigid with rfl | rest
    · refine ⟨(P).petal 0,(P).petal 1,?_,(P).hub_adj _ |>.mpr ⟨0,rfl⟩,
        (P).hub_adj _ |>.mpr ⟨1,rfl⟩,(P).petal_mem_cluster 0,(P).petal_mem_cluster 1⟩
      intro same
      have equal := congrArg Fin.val ((P).petal_injective same)
      have arity : (P).n = n+3 := rfl
      simp only [Fin.val_zero,Fin.val_one] at equal
      omega
    rcases Finset.mem_union.mp rest with petal | onHat
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp petal
      change Index n at i
      refine ⟨(P).hub,(P).petal (i+1 : Index n),(P).hub_ne_petal _,
        ((P).hub_adj _ |>.mpr ⟨i,rfl⟩).symm,?_,(P).hub_mem_cluster,(P).petal_mem_cluster _⟩
      exact (EvenWheelBoundaryReading.petal_edge_iff rotation d geometry.cyclic degree
        geometry.triangular geometry.triangle_facial i (i+1)).mpr (Or.inl rfl)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp onHat
      refine ⟨(P).petal i,(P).petal (i+1 : Index n),?_,
        (WheelHatReading.left_adj rotation d geometry.cyclic degree geometry.triangular _ i).symm,
        (WheelHatReading.right_adj rotation d geometry.cyclic degree geometry.triangular _ i).symm,
        (P).petal_mem_cluster _,(P).petal_mem_cluster _⟩
      intro same
      have equal := (P).petal_injective same
      have zero := add_left_cancel ((add_zero i).trans equal)
      have value := congrArg Fin.val zero
      simp only [Fin.val_zero,Fin.val_one] at value
      omega
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp free
    obtain ⟨a,b,_,first,last,_,different,_,_,atA,atB,_⟩ :=
      CoreWheelEntry.triple rotation geometry d degree profile even i
    exact ⟨a,b,different,first,last,atA,atB⟩

end
end FourColor.CoreWheelFootprint
