import MettapediaFourColor.LocalPortTurnEuler

/-!
# A stopped front needs six pentagons of its own

A positive boundary contribution comes from at most three consecutive
spokes on the outside of the reached set. A positive interior contribution
can only come from a five with no neighbour in the reached set.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable [Fintype W] [G.LocallyFinite] [DecidableEq W]

theorem valence (s : Finset W) (x : W) :
    (spokesIn G s x).card + (spokesIn G sᶜ x).card = G.degree x := by
  have v := Finset.sum_add_sum_compl s (side G x)
  have e : spokesIn G Finset.univ x = G.neighborFinset x := by ext; simp
  simp only [sides,e,card_neighborFinset_eq_degree] at v
  omega

variable (geo : WheelGeometricDomain.Data R)
include geo

theorem positive_runs (i : (spokesIn G s x).Nonempty)
    (j : (spokesIn G sᶜ x).Nonempty) : 0 < (starts R s x).card := by
  obtain ⟨y,e⟩ := j
  obtain ⟨m,a⟩ := mem_spokesIn.mp e
  have b : Border G s x := ⟨_,a,Finset.mem_compl.mp m⟩
  apply Finset.card_pos.mpr
  by_contra f
  have z : starts R s x = ∅ := Finset.not_nonempty_iff_eq_empty.mp f
  exact i.ne_empty (Finset.subset_empty.mp (reach_row geo b z.le (by simp)))

theorem positive_boundary (m : (spokesIn G s x).Nonempty)
    (h : 0 < weight G sᶜ x) : (spokesIn G sᶜ x).card ≤ 3 := by
  by_contra! n
  have r := positive_runs geo m (Finset.card_pos.mp (by omega))
  rw [measure geo,← same_runs geo] at h
  omega

theorem positive_inside (m : ¬(spokesIn G s x).Nonempty)
    (h : 0 < weight G sᶜ x) : G.degree x = 5 ∧ weight G sᶜ x ≤ 1 := by
  have z := Finset.not_nonempty_iff_eq_empty.mp m
  have low := geo.minimum_degree x
  have cnt : (spokesIn G s x).card + (spokesIn G sᶜ x).card = G.degree x :=
    valence (G := G) s x
  rw [z,Finset.card_empty] at cnt
  rw [measure geo] at h ⊢
  omega

theorem positive_step (m : (spokesIn G s x).Nonempty)
    (h : 0 < weight G sᶜ x) (deg : G.degree x ≤ 7) :
    need (G.degree x) ≤ (spokesIn G s x).card := by
  have n := positive_boundary geo m h
  have l := geo.minimum_degree x
  have cnt : (spokesIn G s x).card + (spokesIn G sᶜ x).card = G.degree x :=
    valence (G := G) s x
  unfold need
  split_ifs <;> omega

/-- Fives still at distance at least two from a seed. -/
def remote (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :=
  Finset.univ.filter (fun x => x ∉ s ∧ G.degree x = 5 ∧ ¬(spokesIn G s x).Nonempty)

theorem pressure (c : G.Preconnected) (balance : Euler G)
    (k : Together G s) (n : s.Nonempty) (o : s ≠ Finset.univ) (sub : t ⊆ s)
    (few : (remote G t).card < 6) :
    ∃ x ∉ s, (spokesIn G s x).Nonempty ∧ 0 < weight G sᶜ x := by
  by_contra fail
  have bound : total G sᶜ ≤ ((remote G t).card : ℤ) := by
    have le (x) (mx : x ∈ sᶜ) : weight G sᶜ x ≤ (if x ∈ remote G t then 1 else 0) := by
      by_cases h : 0 < weight G sᶜ x
      · have out := Finset.mem_compl.mp mx
        have empty : ¬(spokesIn G s x).Nonempty := fun a => fail ⟨x,out,a,h⟩
        obtain ⟨d,v⟩ := positive_inside geo empty h
        have far : x ∈ remote G t := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => out (sub j),d,?_⟩
          rintro ⟨y,hy⟩
          obtain ⟨z,e⟩ := mem_spokesIn.mp hy
          exact empty ⟨y,mem_spokesIn.mpr ⟨sub z,e⟩⟩
        rwa [ite_eq_left far]
      split <;> omega
    apply (Finset.sum_le_sum le).trans
    have count : (sᶜ ∩ remote G t).card ≤ (remote G t).card :=
      Finset.card_le_card Finset.inter_subset_right
    simpa using (Int.ofNat_le.mpr count)
  have z := outside geo c balance k n o
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
