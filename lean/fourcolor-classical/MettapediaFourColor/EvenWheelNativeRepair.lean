import MettapediaFourColor.EvenWheelAttachmentReading
import MettapediaFourColor.EvenWheelAmbientModel
import MettapediaFourColor.EvenWheelIndependentHats

/-!
# Native geometry consumes the uniform wheel reconstruction

A degree-five/six profile with disjoint adjacent pentagon pairs supplies
all incidence, independence and shared free-port guards. The actual graph
is transported to the joint wheel model, and every colouring of its exact
quotient reconstructs the same whole exterior colouring. Finite vertex
count strictly decreases. Admissibility of a smaller planar map remains a
separate geometric obligation.
-/

namespace FourColor.EvenWheelNativeRepair

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceOrbitIncidence
open MinimalExceptionalEmbedding (graph rotation)
open EvenWheelBoundaryReading (Index)

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)
  {n : ℕ} (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, (graph original minimal).degree
    (EvenWheelIndependentHats.petal original minimal d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

abbrev Exterior := EvenWheelAmbientModel.Exterior (rotation original minimal) d (n := n)
abbrev exterior := EvenWheelAmbientModel.exterior (rotation original minimal) d (n := n)
abbrev attach := EvenWheelAmbientModel.attach (rotation original minimal) d (n := n)

abbrev modelIso := EvenWheelAmbientModel.iso (rotation original minimal) d
  (MinimalExceptionalEmbedding.cyclic original minimal) degree
  (MinimalExceptionalEmbedding.triangular original minimal)
  (fun _ _ _ => MinimalExceptionalEmbedding.triangle_facial original minimal)

def hats : Set (Exterior original minimal d (n := n)) :=
  {v | v.val ∈ EvenWheelIndependentHats.retained original minimal d degree pairs profile}

def free (i : Index n) : Exterior original minimal d (n := n) :=
  ⟨EvenWheelAttachmentReading.free (rotation original minimal) d
      (MinimalExceptionalEmbedding.cyclic original minimal) degree
      (MinimalExceptionalEmbedding.triangular original minimal) pairs i,
    EvenWheelAttachmentReading.free_ne_hub _ _ _ _ _ _ profile i,
    fun j => EvenWheelAttachmentReading.free_ne_petal _ _ _ _ _ _ profile
      (fun _ _ _ => MinimalExceptionalEmbedding.triangle_facial original minimal) i j⟩

theorem independent : ∀ u ∈ hats original minimal d degree pairs profile,
    ∀ v ∈ hats original minimal d degree pairs profile,
      ¬ (exterior original minimal d).Adj u v := by
  intro u hu v hv
  exact EvenWheelIndependentHats.retained_independent original minimal d degree pairs profile
    u.val hu v.val hv

theorem free_attached (i : Index n) : free original minimal d degree pairs profile i ∈
    attach original minimal d i := by
  change (graph original minimal).Adj (EvenWheelIndependentHats.petal original minimal d i)
    (EvenWheelAttachmentReading.free (rotation original minimal) d
      (MinimalExceptionalEmbedding.cyclic original minimal) degree
      (MinimalExceptionalEmbedding.triangular original minimal) pairs i)
  exact EvenWheelAttachmentReading.free_adj _ _ _ _ _ _ i

theorem free_outside (i : Index n) : free original minimal d degree pairs profile i ∉
    hats original minimal d degree pairs profile := by
  exact EvenWheelAttachmentReading.free_not_retained _ _ _ _ _ _ profile
    (fun _ _ _ => MinimalExceptionalEmbedding.triangle_facial original minimal)
    (fun _ _ _ _ => ExceptionalCoreInduced.four_cycle_chord original minimal) i

theorem attachments (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
    (i : Index n) (v : Exterior original minimal d (n := n))
    (adj : v ∈ attach original minimal d i) :
    v ∈ hats original minimal d degree pairs profile ∨
      v = free original minimal d degree pairs profile i := by
  rcases EvenWheelAttachmentReading.attachments _ _ _ _ _ _ profile disjoint i adj
      v.property.1 v.property.2 with h | h
  · exact Or.inl h
  · exact Or.inr (Subtype.ext h)

theorem paired_free (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
    (i : Index n) (marked : i ∈ pairs) :
    free original minimal d degree pairs profile i =
      free original minimal d degree pairs profile (i + 1) := by
  apply Subtype.ext
  exact EvenWheelAttachmentReading.paired_free _ _ _ _ _ _ profile disjoint i marked

theorem hat_incident (v : Exterior original minimal d (n := n))
    (kept : v ∈ hats original minimal d degree pairs profile) :
    ∃ i : Index n, v ∈ attach original minimal d i := by
  rcases kept with ⟨i, _hi, eq⟩
  refine ⟨i, ?_⟩
  change (graph original minimal).Adj (EvenWheelIndependentHats.petal original minimal d i) v.val
  rw [← eq]
  exact (EvenWheelIndependentHats.petal_hat_iff original minimal d degree pairs profile i i).mpr
    (Or.inl rfl)

abbrev ReducedVertex := Option {v : Exterior original minimal d (n := n) //
  v ∉ hats original minimal d degree pairs profile}

def source : SimpleGraph (ReducedVertex original minimal d degree pairs profile) :=
  EvenWheelJointRepair.source (exterior original minimal d) (attach original minimal d)
    (hats original minimal d degree pairs profile)

def quotient : OrbitFace original.toRotationSystem →
    ReducedVertex original minimal d degree pairs profile :=
  EvenWheelJointRepair.quotient (n := n + 3) (hats original minimal d degree pairs profile) ∘
    (modelIso original minimal d degree).symm

theorem quotient_surjective : Function.Surjective
    (quotient original minimal d degree pairs profile) :=
  (EvenWheelJointRepair.quotient_surjective (n := n + 3)
    (hats original minimal d degree pairs profile)).comp
      (modelIso original minimal d degree).symm.surjective

/-- The reduced graph is exactly the map of the actual graph by its
displayed quotient. Every retained adjacency is justified in both directions. -/
theorem source_eq : source original minimal d degree pairs profile =
    (graph original minimal).map (quotient original minimal d degree pairs profile) := by
  ext x y
  let E := modelIso original minimal d degree
  constructor
  · rintro ⟨different, u, v, edge, hu, hv⟩
    refine ⟨different, E u, E v, E.map_adj_iff.mpr edge, ?_, ?_⟩
    · change EvenWheelJointRepair.quotient (hats original minimal d degree pairs profile)
        (E.symm (E u)) = x
      rw [E.symm_apply_apply]
      exact hu
    · change EvenWheelJointRepair.quotient (hats original minimal d degree pairs profile)
        (E.symm (E v)) = y
      rw [E.symm_apply_apply]
      exact hv
  · rintro ⟨different, u, v, edge, hu, hv⟩
    exact ⟨different, E.symm u, E.symm v, E.symm.map_adj_iff.mpr edge, hu, hv⟩

/-- Every quotient colouring reconstructs the original graph, preserving
the entire exterior witness and the hub colour. No good source is assumed. -/
theorem reconstruct (even : Even (n + 5)) (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
    (C : (source original minimal d degree pairs profile).Coloring Color) :
    ∃ full : (graph original minimal).Coloring Color,
      (∀ v : Exterior original minimal d (n := n), full v.val =
        C (quotient original minimal d degree pairs profile v.val)) ∧ full d.fst = C none := by
  obtain ⟨repaired, agrees, hub⟩ := EvenWheelJointRepair.reconstruct
    (exterior original minimal d) (attach original minimal d)
    (hats original minimal d degree pairs profile) (free original minimal d degree pairs profile)
    even (independent original minimal d degree pairs profile)
    (attachments original minimal d degree pairs profile disjoint)
    (free_attached original minimal d degree pairs profile)
    (free_outside original minimal d degree pairs profile) C
  let E := modelIso original minimal d degree
  let full : (graph original minimal).Coloring Color := .mk (fun v => repaired (E.symm v))
    (fun edge => repaired.valid (E.symm.map_adj_iff.mpr edge))
  refine ⟨full, ?_, ?_⟩
  · intro v
    have back : E.symm v.val = Sum.inl v := E.symm_apply_apply (Sum.inl v)
    change repaired (E.symm v.val) = C
      (EvenWheelJointRepair.quotient (hats original minimal d degree pairs profile) (E.symm v.val))
    rw [back]
    exact agrees v
  · have back : E.symm d.fst = Sum.inr none := E.symm_apply_apply (Sum.inr none)
    change repaired (E.symm d.fst) = _
    rw [back]
    exact hub

theorem strict_descent : Nat.card (ReducedVertex original minimal d degree pairs profile) <
    Nat.card (OrbitFace original.toRotationSystem) := by
  classical
  let : Fintype (Exterior original minimal d (n := n)) := Fintype.ofFinite _
  have smaller := EvenWheelJointRepair.strict_descent (n := n + 3)
    (hats original minimal d degree pairs profile)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at smaller
  exact smaller.trans_eq (Nat.card_congr (modelIso original minimal d degree).toEquiv)

/-- The actual collapsed fibre is connected. Its paths are transported
from the same wheel model used for reconstruction. -/
theorem contracted_connected : ((graph original minimal).induce
    {v | quotient original minimal d degree pairs profile v = none}).Connected := by
  let E := modelIso original minimal d degree
  let K := {u | EvenWheelJointRepair.quotient (n := n + 3)
    (hats original minimal d degree pairs profile) u = none}
  let L := {v | quotient original minimal d degree pairs profile v = none}
  have bijection : Set.BijOn E K L := by
    refine ⟨?_, fun _ _ _ _ eq => E.injective eq, ?_⟩
    · intro u hu
      change EvenWheelJointRepair.quotient (hats original minimal d degree pairs profile)
        (E.symm (E u)) = none
      rw [E.symm_apply_apply]
      exact hu
    · intro v hv
      exact ⟨E.symm v, hv, E.apply_symm_apply v⟩
  apply (E.induce bijection).connected_iff.mp
  exact EvenWheelJointRepair.contracted_cluster_connected
    (exterior original minimal d) (attach original minimal d)
    (hats original minimal d degree pairs profile)
    (hat_incident original minimal d degree pairs profile)

end
end FourColor.EvenWheelNativeRepair
