import Mettapedia.Combinatorics.WitnessRigidity.ServiceWalk

/-!
# Intrinsic reachability from offer sets with no spare capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}
variable {Y' : Type*} [Preorder Y'] {d' : X → Y'} {s' : Z → Y'}
variable {r' : X → ℚ} {w' : Z → ℚ}
variable {P : X → Z → ℚ} {k : ℚ}

/-- Requests forced into a set of offers. -/
def confined (d : X → Y) (s : Z → Y) (v : Finset Z) :=
  univ.filter (fun x => ∀ z, d x ≤ s z → z ∈ v)

theorem Allocation.confined (ha : Allocation d s w P) (he : Extends d s d' s')
    (v : Finset Z) :
    ((Service.confined d' s' v).card : ℚ) = ∑ z ∈ v, w z ↔
      ∀ z ∈ v, ∀ t, Arrow P d' s' z t → t ∈ v := by
  rw [ha.saturation (Service.confined d' s' v) v (fun x hx z hz =>
    (mem_filter.mp hx).2 z (he _ _ (ha.support x z hz)))]
  constructor
  · rintro hc z hz t ⟨x,hx,ht⟩
    exact (mem_filter.mp (hc z hz x hx)).2 _ ht
  intro hc z hz x hx
  exact mem_filter.mpr ⟨mem_univ _,fun t ht => hc z hz t ⟨x,hx,ht⟩⟩

theorem Allocation.reach (ha : Allocation d s w P) (he : Extends d s d' s')
    {z t : Z} :
    Reach P d' s' z t ↔
      ∀ v : Finset Z, z ∈ v → ((Service.confined d' s' v).card : ℚ) =
        ∑ j ∈ v, w j → t ∈ v := by
  constructor
  · intro h v hz hv
    have hc := (ha.confined he v).mp hv
    induction h with
    | refl => exact hz
    | tail _ ht ih => exact hc _ ih _ ht
  intro h
  let v := univ.filter (Reach P d' s' z)
  have hc : ((Service.confined d' s' v).card : ℚ) = ∑ j ∈ v, w j :=
    (ha.confined he v).mpr fun i hi j ht =>
      mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.tail (mem_filter.mp hi).2 ht⟩
  exact (mem_filter.mp (h v (mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩) hc)).2

theorem Allocation.same_reach (ha : Allocation d s w P) (he : Extends d s d' s')
    {Q : X → Z → ℚ} (hb : Allocation d' s' w Q) :
    Reach P d' s' = Reach Q d' s' := by
  funext z t
  exact propext ((ha.reach he).trans (hb.reach (fun _ _ h => h)).symm)

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
