import MettapediaFourColor.SphericalSixStarSupply

/-!
# Curvature localizes the obstruction to an all-six star

For a spherical triangulation of minimum degree five, let `Q` be the sum
of `degree - 6` over vertices of degree at least seven, and let `h` count
those vertices. Actual Euler curvature gives `12 + Q` degree-five
vertices. Their closed-neighbourhood budget, together with the high-degree
vertices, is exactly `72 + 7 * (Q + h)`, at most `72 + 14 * Q`.

Exceeding either bound supplies an actual all-six star. No bound on the
maximum degree, colouring theorem or configuration certificate is used.
-/

namespace FourColor.CurvatureSixStarSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

def fives : Finset V := by
  classical
  exact Finset.univ.filter fun v => G.degree v = 5

def high : Finset V := by
  classical
  exact Finset.univ.filter fun v => 7 ≤ G.degree v

def highCount : ℕ := (high G).card

/-- Each summand is taken only where the degree is at least seven.
Signed Euler curvature is kept separate from this natural-valued sum. -/
def negativeCurvature : ℕ := ∑ v ∈ high G, (G.degree v - 6)

theorem highCount_le_negativeCurvature : highCount G ≤ negativeCurvature G := by
  classical
  calc
    highCount G = ∑ _v ∈ high G, 1 := by simp [highCount]
    _ ≤ ∑ v ∈ high G, (G.degree v - 6) := by
      apply Finset.sum_le_sum
      intro v hv
      have bound : 7 ≤ G.degree v := (Finset.mem_filter.mp hv).2
      omega
    _ = negativeCurvature G := rfl

/-- The signed identity is proved before applying natural-number
arithmetic, so no negative curvature is lost through truncation. -/
theorem curvature_decomposition (minimum : ∀ v, 5 ≤ G.degree v) :
    (∑ v : V, (6 - (G.degree v : ℤ))) =
      ((fives G).card : ℤ) - (negativeCurvature G : ℤ) := by
  classical
  have term (v : V) : (6 - (G.degree v : ℤ)) =
      (if G.degree v = 5 then (1 : ℤ) else 0) -
      (if 7 ≤ G.degree v then ((G.degree v - 6 : ℕ) : ℤ) else 0) := by
    have lower := minimum v
    split_ifs <;> omega
  have low : (∑ v : V, if G.degree v = 5 then (1 : ℤ) else 0) =
      ((fives G).card : ℤ) := by
    simpa only [fives] using
      (Finset.sum_boole (R := ℤ) (fun v : V => G.degree v = 5) Finset.univ)
  have large : (∑ v : V,
      if 7 ≤ G.degree v then ((G.degree v - 6 : ℕ) : ℤ) else 0) =
      (negativeCurvature G : ℤ) := by
    simp [negativeCurvature, high, Finset.sum_filter]
  calc
    _ = ∑ v : V, ((if G.degree v = 5 then (1 : ℤ) else 0) -
        (if 7 ≤ G.degree v then ((G.degree v - 6 : ℕ) : ℤ) else 0)) :=
      Finset.sum_congr rfl (fun v _ => term v)
    _ = _ := by rw [Finset.sum_sub_distrib, low, large]

theorem fives_eq_of_curvature (minimum : ∀ v, 5 ≤ G.degree v)
    (balance : (∑ v : V, (6 - (G.degree v : ℤ))) = 12) :
    (fives G).card = 12 + negativeCurvature G := by
  have split := curvature_decomposition G minimum
  omega

open scoped Classical in
theorem defects_eq_union (minimum : ∀ v, 5 ≤ G.degree v) :
    SixStarCounting.defects G = fives G ∪ high G := by
  classical
  ext v
  simp only [SixStarCounting.defects, fives, high, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have lower := minimum v
  omega

theorem fives_high_disjoint : Disjoint (fives G) (high G) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hh
  have five : G.degree v = 5 := (Finset.mem_filter.mp hv).2
  have large : 7 ≤ G.degree v := (Finset.mem_filter.mp hh).2
  omega

theorem budget_of_minimum_five (minimum : ∀ v, 5 ≤ G.degree v) :
    (∑ v ∈ SixStarCounting.defects G, (G.degree v + 1)) =
      6 * (fives G).card + negativeCurvature G + 7 * highCount G := by
  classical
  rw [defects_eq_union G minimum, Finset.sum_union (fives_high_disjoint G)]
  have low : (∑ v ∈ fives G, (G.degree v + 1)) = 6 * (fives G).card := by
    calc
      _ = ∑ _v ∈ fives G, 6 := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [(Finset.mem_filter.mp hv).2]
      _ = _ := by simp [Nat.mul_comm]
  have large : (∑ v ∈ high G, (G.degree v + 1)) =
      negativeCurvature G + 7 * highCount G := by
    calc
      _ = ∑ v ∈ high G, ((G.degree v - 6) + 7) := by
        apply Finset.sum_congr rfl
        intro v hv
        have lower : 7 ≤ G.degree v := (Finset.mem_filter.mp hv).2
        omega
      _ = _ := by simp [Finset.sum_add_distrib, negativeCurvature, highCount, Nat.mul_comm]
  rw [low, large]
  omega

theorem budget_eq_of_curvature (minimum : ∀ v, 5 ≤ G.degree v)
    (balance : (∑ v : V, (6 - (G.degree v : ℤ))) = 12) :
    (∑ v ∈ SixStarCounting.defects G, (G.degree v + 1)) =
      72 + 7 * (negativeCurvature G + highCount G) := by
  rw [budget_of_minimum_five G minimum, fives_eq_of_curvature G minimum balance]
  omega

theorem exact_bound_le_coarse :
    72 + 7 * (negativeCurvature G + highCount G) ≤ 72 + 14 * negativeCurvature G := by
  have bound := highCount_le_negativeCurvature G
  omega

theorem supply_of_curvature (minimum : ∀ v, 5 ≤ G.degree v)
    (balance : (∑ v : V, (6 - (G.degree v : ℤ))) = 12)
    (large : 72 + 7 * (negativeCurvature G + highCount G) < Fintype.card V) :
    SixStarCounting.AllSixStar G := by
  apply SixStarCounting.exists_of_budget_lt G
  rw [budget_eq_of_curvature G minimum balance]
  exact large

theorem coarse_supply_of_curvature (minimum : ∀ v, 5 ≤ G.degree v)
    (balance : (∑ v : V, (6 - (G.degree v : ℤ))) = 12)
    (large : 72 + 14 * negativeCurvature G < Fintype.card V) :
    SixStarCounting.AllSixStar G :=
  supply_of_curvature G minimum balance (lt_of_le_of_lt (exact_bound_le_coarse G) large)

variable [DecidableEq V] [DecidableRel G.Adj]

/-- Euler and complete graph-dart partitions supply the signed balance;
it is not an extra curvature hypothesis on the spherical triangulation. -/
theorem fives_eq (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
    (minimum : ∀ v, 5 ≤ G.degree v) :
    (fives G).card = 12 + negativeCurvature G :=
  fives_eq_of_curvature G minimum (SphericalSixStarSupply.curvature G rotation sphere)

theorem budget_eq (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
    (minimum : ∀ v, 5 ≤ G.degree v) :
    (∑ v ∈ SixStarCounting.defects G, (G.degree v + 1)) =
      72 + 7 * (negativeCurvature G + highCount G) :=
  budget_eq_of_curvature G minimum (SphericalSixStarSupply.curvature G rotation sphere)

theorem supply (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
    (minimum : ∀ v, 5 ≤ G.degree v)
    (large : 72 + 7 * (negativeCurvature G + highCount G) < Fintype.card V) :
    SixStarCounting.AllSixStar G :=
  supply_of_curvature G minimum (SphericalSixStarSupply.curvature G rotation sphere) large

theorem coarse_supply (rotation : Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (minimum : ∀ v, 5 ≤ G.degree v)
    (large : 72 + 14 * negativeCurvature G < Fintype.card V) :
    SixStarCounting.AllSixStar G :=
  coarse_supply_of_curvature G minimum
    (SphericalSixStarSupply.curvature G rotation sphere) large

end
end FourColor.CurvatureSixStarSupply
