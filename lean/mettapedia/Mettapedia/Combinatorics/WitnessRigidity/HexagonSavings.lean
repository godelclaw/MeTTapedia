import Mettapedia.Combinatorics.WitnessRigidity.HexagonRates

/-!
# Linear auxiliary savings with both local promises

The correction is a bit along a single nonzero direction. Its value
can depend on both letters. All inputs are tested soundly, but only
masks up to a linear weight are promised to have a lift.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing

abbrev Blocks (n : ℕ) := Option (Fin (2112*n-1))
abbrev Places (n : ℕ) := Sites 9 24 n
abbrev Keys (n : ℕ) := Store (Groups 24 n) (Fields 9 24) (Choices 9) (Slots n) (Blocks n)
abbrev Values (n : ℕ) := Reply (Groups 24 n) (Fields 9 24) (Choices 9) (Slots n) (Blocks n)

theorem sizes {n : ℕ} (hn : 0 < n) :
    Fintype.card (Places n) = 12672*n ∧ finrank F (Keys n) = 11616*n+2 ∧
      finrank F (Values n) = 43824*n+3 := by
  have b : Fintype.card (Blocks n) = 2112*n := by
    simp [Blocks]; omega
  have r := Routing.sizes 9 24 n
  change Fintype.card (Places n) = 12672*n ∧
    Fintype.card (Aux (Groups 24 n) (Fields 9 24) (Choices 9) (Slots n)) = 1056*n at r
  have k : finrank F (Keys n) = 11616*n+2 := by rw [stored,b,r.2]; ring
  refine ⟨r.1,k,?_⟩
  rw [finrank_prod,show finrank F (Store _ _ _ _ _) = _ from k,finrank_prod,finrank_prod]
  simp only [finrank_self,Vec,finrank_pi_fintype,sum_const,card_univ,smul_eq_mul,b]
  simp [Tests,Cell,Guard,Groups,Choices,Slots,Fields]
  ring

theorem savings (n : ℕ) (hn : 0 < n) :
    Fintype.card (Places n) = 12672*n ∧
    finrank F (Keys n) = 11616*n+2 ∧
    finrank F (Values n) = 43824*n+3 ∧
    ∃ q : Point (Places n) (Keys n) → Values n, Partial q n := by
  obtain ⟨sites,keys,vals⟩ := sizes hn
  obtain ⟨f,r⟩ := tables (q := 24) (a := 9) (by decide) hn (by decide)
  have size : Fintype.card (Places n) = Fintype.card (Blocks n × Cell) := by
    rw [sites]
    simp [Blocks,Cell]
    omega
  let e := Fintype.equivOfCardEq size
  refine ⟨sites,keys,vals,combined e f,partial_of_routes e r ?_ ?_⟩
  · simp [Cell]; omega
  rw [show Fintype.card (Aux _ _ _ _) = _ from (Routing.sizes 9 24 n).2]
  simp [Cell]
  omega

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
