import MettapediaFourColor.StraightPoleSevenCost

/-!
# Read the only tight seven in native cyclic order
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

open Station
def Staggered (R : Data G) (a : W) : Prop :=
  G.degree a = 7 ∧ ∃ d : G.Dart, d.fst = a ∧ ∀ i, rowTier R d i = sevenBeat i

def tag : Station → Fin 3
  | soleFive | otherFive => 0
  | sixSite => 1
  | topSite => 2

theorem tag_tier (s : Station) : degreeTag (tag s) = tier s := by cases s <;> rfl

variable (h : Guards R) (high : 7 ≤ G.degree a) (cheap : valueAt G a < 226)
include geo h high cheap

theorem seven_alone (seven : G.degree a = 7) (lone : ¬Touch G a) : False := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  have shape : rowTier (n := 2) R d = fun _ => 6 := by
    funext i
    have ax : G.Adj a (places R d i) := petal_adjacent R d _
    have lb := geo.minimum_degree (places R d i)
    have no : G.degree (places R d i) ≠ 5 :=
      fun q => h.bad a high lone (single_seven seven lone ax q)
    have ub : ¬7 ≤ G.degree (places R d i) := fun q => lone ⟨_,ax,q⟩
    exact (tier_of lb).2.1.mpr (by omega)
  have read := value_quote geo d (n := 2) seven h high
  rw [shape] at read
  exact (show 226 ≤ rimQuote (n := 2) (fun _ => 6) by decide +kernel).not_gt (read.trans_lt cheap)

theorem seven_tight (noTurn : ¬SoleTurn G) (seven : G.degree a = 7) :
    225 ≤ valueAt G a ∧ Staggered R a := by
  by_cases touch : Touch G a
  case neg => exact (seven_alone geo h high cheap seven touch).elim
  obtain ⟨x,e,big⟩ := touch
  obtain ⟨d,hd,last⟩ := expose (n := 2) (R := R) e.symm
  subst a
  let f : Index 2 → ℕ := rowTier R d
  let c (i : Index 2) := tag (station G (places R d i))
  have read (i : Index 2) : degreeTag (c i) = f i := tag_tier _
  have shape : ![degreeTag (c 0),degreeTag (c 1),degreeTag (c 2),degreeTag (c 3),
      degreeTag (c 4),degreeTag (c 5),7] = f := by
    funext i
    fin_cases i <;> try exact read _
    exact ((tier_of (geo.minimum_degree (places R d (6 : Index 2)))).2.2.mpr
      (show 7 ≤ G.degree (petal R d (-Arc.last 2)) by rwa [last])).symm
  have test := seven_cost (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape] at test
  have bd := sharp_quote geo d seven h noTurn
  rcases test (bd.trans (by omega)) with ⟨j,w⟩|⟨low,m⟩|⟨cost,j,hit⟩
  · simp only [f,rowTier,(tier_of (geo.minimum_degree _)).1] at w
    exact (h.shut (four_window geo d seven j w)).elim
  · have small : G.degree d.snd ≤ 6 := by
      have u : ¬7 ≤ G.degree (places R d (0 : Index 2)) :=
        fun high => low ((tier_of (geo.minimum_degree _)).2.2.mpr high)
      change ¬7 ≤ G.degree ((R.vertexRotation ^ (0 : ℕ)) d).snd at u
      rw [pow_zero] at u
      exact Nat.le_of_not_gt u
    simp only [cornerSeven,twoGaps,f,rowTier,(tier_of (geo.minimum_degree _)).1,
      (tier_of (geo.minimum_degree _)).2.1] at m
    rcases m with l|r
    · exact (h.closed d seven small (cornerSeven_open l)).elim
    exact (h.closed d seven small (twoGaps_open r)).elim
  refine ⟨cost.trans bd,seven,WheelNeighborhood.around R d (-j).val,
    WheelNeighborhood.around_fst R d _,?_⟩
  intro i
  unfold rowTier places
  rw [petal_turn geo d (n := 2) seven (-j) (-i),show -j + -i = -(j+i) by abel]
  exact hit i

end
end FourColor.Augment.Local.Straight.Surround
