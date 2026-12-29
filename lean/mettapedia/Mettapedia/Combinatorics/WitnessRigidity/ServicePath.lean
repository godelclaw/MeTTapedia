import Mettapedia.Combinatorics.WitnessRigidity.ServiceClosed

/-!
# A directed path detects strict deficiency improvement, including ties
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

def Reach (P : X → Z → ℚ) (d' : X → Y') (s' : Z → Y') :=
  Relation.ReflTransGen (Arrow P d' s')

def Crosses (P : X → Z → ℚ) (d' : X → Y') (s' : Z → Y') (w : Z → ℚ) (k : ℚ) :=
  ∃ z t, k < w z ∧ w t < k ∧ Reach P d' s' z t

omit [Fintype X] in
theorem Closed.reach {v : Finset Z} (hc : Closed P d' s' w k v)
    {z t : Z} (hz : z ∈ v) (hr : Reach P d' s' z t) : t ∈ v := by
  induction hr with
  | refl => exact hz
  | tail _ he ih => exact hc.2.2 _ ih _ he

omit [Fintype X] in
theorem closed_iff :
    (∃ v, Closed P d' s' w k v) ↔ ¬ Crosses P d' s' w k := by
  constructor
  · rintro ⟨v,hv⟩ ⟨z,t,hz,ht,hr⟩
    have hu := hv.reach (hv.1 (mem_filter.mpr ⟨mem_univ _,hz⟩)) hr
    exact ht.not_ge (hv.2.1 _ hu)
  intro hn
  let v := univ.filter (fun t => ∃ z, k < w z ∧ Reach P d' s' z t)
  refine ⟨v,?_,?_,?_⟩
  · exact fun z hz => mem_filter.mpr
      ⟨mem_univ _,z,(mem_filter.mp hz).2,Relation.ReflTransGen.refl⟩
  · intro t ht
    obtain ⟨z,hz,hr⟩ := (mem_filter.mp ht).2
    exact le_of_not_gt fun h => hn ⟨z,t,hz,h,hr⟩
  intro t ht j he
  obtain ⟨z,hz,hr⟩ := (mem_filter.mp ht).2
  exact mem_filter.mpr ⟨mem_univ _,z,hz,Relation.ReflTransGen.tail hr he⟩

theorem Profile.path (h : Profile d s r w) (ha : Allocation d s w P)
    (he : Extends d s d' s') (h' : Profile d' s' r' w') (hk : 0 ≤ k) :
    excess w' k < excess w k ↔ Crosses P d' s' w k := by
  rw [← not_iff_not,not_lt,← closed_iff]
  exact ⟨h.closed ha he h' hk,fun ⟨v,hv⟩ => hv.bound ha he h' hk⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
