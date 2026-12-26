import MettapediaFourColor.LocalPortBarrierGap

/-!
# Counting the exits of a ring

Each vertex with two neighbours in the ring has at most one exit.
An interior vertex has none. Subtract the interior set before
counting the available ports.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

def Ringed (K : SimpleGraph V) (W : Finset V) :=
  ∀ i ∈ W, ∃ j ∈ W, ∃ k ∈ W, K.Adj i j ∧ K.Adj i k ∧ j ≠ k

include g in
theorem Ringed.bound (h : Ringed K W) (sub : A ⊆ W) (shield : Apart K A Wᶜ) :
    cost K W ≤ W.card - A.card := by
  let n := fun i => (K.neighborFinset i \ W).card
  have rest (i : V) (u : i ∈ W \ A) : n i ≤ 1 := by
    obtain ⟨j,p,k,q,e,f,d⟩ := h i (Finset.mem_sdiff.mp u).1
    have incl : ({j,k} : Finset V) ⊆ K.neighborFinset i ∩ W := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_inter,
        mem_neighborFinset]
      exact ⟨⟨e,p⟩,f,q⟩
    have t := Finset.card_le_card incl
    rw [Finset.card_pair d] at t
    have v := Finset.card_sdiff_add_card_inter (K.neighborFinset i) W
    rw [degree g] at v
    unfold n
    omega
  have stop (i : V) (u : i ∈ A) : n i = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j t
    obtain ⟨e,v⟩ := Finset.mem_sdiff.mp t
    exact shield.2 u (Finset.mem_compl.mpr v) ((mem_neighborFinset _ _ _).mp e)
  rw [sum_exits]
  change ∑ i ∈ W, n i ≤ _
  rw [← Finset.sum_sdiff sub,Finset.sum_eq_zero stop,add_zero]
  apply (Finset.sum_le_sum rest).trans
  rw [Finset.sum_const,Finset.card_sdiff_of_subset sub,smul_eq_mul,mul_one]

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
