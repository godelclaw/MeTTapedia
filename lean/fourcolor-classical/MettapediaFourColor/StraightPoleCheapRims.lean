import MettapediaFourColor.StraightPoleValue

/-!
# Seven and eight spokes at low weighted value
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
variable (h : Guards R) (high : 7 ≤ G.degree a) (cheap : valueAt G a < 215)
include geo h high cheap

theorem seven_solo (seven : G.degree a = 7) (lone : ¬Touch G a) : False := by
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
  exact (show 215 ≤ rimQuote (n := 2) (fun _ => 6) by decide +kernel).not_gt (read.trans_lt cheap)

theorem seven_marked (seven : G.degree a = 7) (unique : ¬JointAt G a) : False := by
  by_cases touch : Touch G a
  case neg => exact seven_solo geo h high cheap seven touch
  obtain ⟨x,e,big⟩ := touch
  obtain ⟨d,hd,last⟩ := expose (n := 2) (R := R) e.symm
  subst a
  let f : Index 2 → ℕ := rowTier R d
  let c (i) := decide (f i = 5)
  have small (i : Index 2) (ne : i ≠ 6) :
      G.degree (places R d i) = 5 ∨ G.degree (places R d i) = 6 := by
    have b : ¬7 ≤ G.degree (places R d i) := by
      intro q
      refine unique ⟨_,_,?_,petal_adjacent R d _,q,e,big⟩
      intro eq
      exact ne (neg_injective (petal_injective R d geo.cyclic (n := 2) seven
        (show petal R d (-i) = petal R d (-(6 : Index 2)) from eq.trans last.symm)))
    have := geo.minimum_degree (places R d i)
    omega
  have read (i : Index 2) (ne : i ≠ 6) : readFlag (c i) = f i := by
    have t := tier_of (geo.minimum_degree (places R d i))
    have low : f i = 5 ∨ f i = 6 := (small i ne).imp t.1.mpr t.2.1.mpr
    rcases low with u|u <;> simp [readFlag,c,u]
  have shape : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
      readFlag (c 4),readFlag (c 5),7] = f := by
    funext i
    fin_cases i <;> try exact read _ (by decide)
    exact ((tier_of (geo.minimum_degree (places R d (6 : Index 2)))).2.2.mpr
      (show 7 ≤ G.degree (petal R d (-Arc.last 2)) by rwa [last])).symm
  have test := seven_quote (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape] at test
  have hit := test ((value_quote geo d (n := 2) seven h high).trans_lt cheap)
  have low : G.degree d.snd ≤ 6 := (small 0 (by decide)).elim (fun k => k.le.trans (by decide)) Eq.le
  simp only [cornerSeven,openBend,quadSeven,f,rowTier,(tier_of (geo.minimum_degree _)).1,
    (tier_of (geo.minimum_degree _)).2.1] at hit
  rcases hit with u|u|⟨j,w⟩
  · exact h.closed d seven low (cornerSeven_open u)
  · exact h.closed d seven low (openBend_open u)
  exact h.shut (four_window geo d seven j w)

theorem eight_solo (eight : G.degree a = 8) (lone : ¬Touch G a) : False := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  have low (i : Index 3) : G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6 := by
    have ub : ¬7 ≤ G.degree (petal R d i) := fun q => lone ⟨_,petal_adjacent R d _,q⟩
    have := geo.minimum_degree (petal R d i)
    omega
  let f : Index 3 → ℕ := rowTier R d
  have small (i) : f i = 5 ∨ f i = 6 :=
    (low (-i)).imp (tier_of (geo.minimum_degree _)).1.mpr (tier_of (geo.minimum_degree _)).2.1.mpr
  obtain ⟨c,read⟩ := read_row small
  have shape : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
      readFlag (c 4),readFlag (c 5),readFlag (c 6),readFlag (c 7)] = f := by
    simp only [read]
    funext i
    fin_cases i <;> rfl
  have test := eight_quote (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)
  dsimp only at test
  rw [shape] at test
  have hit := test ((value_quote geo d (n := 3) eight h high).trans_lt cheap)
  apply h.bad a high lone
  simp only [Marks,f,rowTier,(tier_of (geo.minimum_degree _)).1] at hit
  rcases hit with m|m|m|m
  · exact marked_fit geo mirrorEight_order mirrorEight_repair d eight low m
  · exact marked_fit geo splitEight_order splitEight_repair d eight low m
  · exact marked_fit geo alternatingEight_order alternatingEight_repair d eight low m
  exact marked_fit geo offsetEight_order offsetEight_repair d eight low m

end
end FourColor.Augment.Local.Straight.Surround
