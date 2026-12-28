import MettapediaFourColor.StraightPoleCrowdedLarge
import MettapediaFourColor.StraightPoleTwoSenders
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Distinct receiving heptagons throughout the map
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

open Port.Dual

def available (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  (G.neighborFinset a).filter fun b => G.degree b = 7 ∧ ¬ Crowded G b

def Allocated (G : SimpleGraph W) [G.LocallyFinite] :=
  ∃ f : {a : W // Sends G a} → W, Function.Injective f ∧
    ∀ a, G.Adj a.val (f a) ∧ G.degree (f a) = 7 ∧ ¬ Crowded G (f a)

omit [Fintype W] in
theorem mem_available : b ∈ available G a ↔ G.Adj a b ∧ G.degree b = 7 ∧ ¬ Crowded G b := by
  simp [available]

variable (h : Guards R) (none : ¬OppositeWings G)
include geo h none

theorem sender_degree (sa : Sends G a) : 2 ≤ (available G a).card := by
  obtain ⟨b,c,ne,ab,db,ac,dc⟩ := two_sevens geo h sa
  have apart := crowded_apart geo h none
  exact Finset.one_lt_card.mpr
    ⟨b,mem_available.mpr ⟨ab,db,fun cb => apart sa.1 cb ab⟩,
      c,mem_available.mpr ⟨ac,dc,fun cc => apart sa.1 cc ac⟩,ne⟩

theorem allocate : Allocated G := by
  classical
  let S := {a : W // Sends G a}
  let t (a : S) := available G a.val
  have hall (s : Finset S) : s.card ≤ (s.biUnion t).card := by
    let r (a : S) (b : W) := b ∈ t a
    have low (a : S) (m : a ∈ s) : 2 ≤ ((s.biUnion t).bipartiteAbove r a).card := by
      refine (sender_degree geo h none a.property).trans (Finset.card_le_card ?_)
      exact fun b h => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨a,m,h⟩,h⟩
    have high (b) (m : b ∈ s.biUnion t) : (s.bipartiteBelow r b).card ≤ 2 := by
      obtain ⟨a,_,mb⟩ := Finset.mem_biUnion.mp m
      have db := (mem_available.mp mb).2.1
      let F : S → W := Subtype.val
      have inj : Function.Injective F := Subtype.val_injective
      rw [← Finset.card_image_of_injective _ inj]
      apply two_senders geo h none db
      intro c mc
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mc
      exact ⟨(mem_available.mp (Finset.mem_filter.mp hj).2).1.symm,j.property.1⟩
    have := Finset.card_mul_le_card_mul r low high
    omega
  obtain ⟨f,inj,hit⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,inj,fun a => mem_available.mp (hit a)⟩

end
end FourColor.Augment.Local.Straight.Surround
