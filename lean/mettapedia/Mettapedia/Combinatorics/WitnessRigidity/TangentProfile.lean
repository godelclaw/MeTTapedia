import Mettapedia.Combinatorics.WitnessRigidity.TangentPartition

/-!
# A capacity bound for every midpoint
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Tangent

open Lift

open Twin Palette
variable {I Y Z : Type*} [Fintype I] [AddCommGroup Y] [Module F Y]
  [Fintype Z] [AddCommGroup Z] [Module F Z] {Q : Vec I × Vec I × Z → Y}

theorem profile (q : Quadratic Q) (s : Exact Q) (x b : Vec I) :
    ∃ n : Z → ℕ, (∑ z, n z) = 3^Fintype.card I ∧
      (∀ z, n z ≤ 3^defect q (x,b,z)) ∧
      ∀ z, Q (x,b,z) = 0 →
        2*n z ≤ 3^defect q (x,b,z) + 3^Clash.supportSize x := by
  classical
  obtain ⟨u,f,g,k⟩ := partition s x b
  refine ⟨fun z => (f z).card,g,?_,?_⟩
  · intro z
    obtain ⟨w,h⟩ := k z
    simpa only [Fintype.card_coe] using h.bound q
  intro z v
  obtain ⟨w,h⟩ := k z
  simpa only [Fintype.card_coe] using h.true_bound q s v

theorem aggregate [DecidableEq Y] (q : Quadratic Q) (s : Exact Q) (x b : Vec I) :
    2*3^Fintype.card I ≤ ∑ z, (3^defect q (x,b,z) +
      (if Q (x,b,z) = 0 then min (3^defect q (x,b,z)) (3^Clash.supportSize x)
        else 3^defect q (x,b,z))) := by
  obtain ⟨n,e,l,k⟩ := profile q s x b
  rw [← e,mul_sum]
  apply sum_le_sum
  intro z _
  have g := l z
  split
  · next v => have := k z v; omega
  omega

theorem rank_defect (q : Quadratic Q) (c : Vec I × Vec I × Z) :
    rank q c + defect q c = Fintype.card I + finrank F Z := by
  classical
  unfold rank defect
  rw [LinearMap.finrank_range_add_finrank_ker,finrank_prod,show finrank F (Vec I) = Fintype.card I from finrank_pi _]

end Tangent
end Mettapedia.Combinatorics.WitnessRigidity
