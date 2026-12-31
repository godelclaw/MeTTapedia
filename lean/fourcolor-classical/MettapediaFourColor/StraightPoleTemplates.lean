import MettapediaFourColor.StraightPoleSharedPayment
import MettapediaFourColor.LocalPortBandMirror

/-!
# Recognizing a repair from marked sites on a wheel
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

open Port.Dual.Moment Fin.NatCast

namespace Incidence

/-- An upper bound on the widths together with its actual recolouring law. -/
structure Template (n k : ℕ) [NeZero k] where
  shape : Layout n k
  numbered : Row.Numbered shape
  win : Row.Repair shape

namespace Template
variable {n k : ℕ} [NeZero k]

def mirror (C : Template n k) : Template n k :=
  ⟨Band.reflected C.shape,Band.reflect_numbered C.numbered,
    Band.reflect_repair C.numbered C.win⟩

def reads (C : Template n k) (s : Finset (Index n)) :=
  decide (∃ j : Index n, ∀ i, C.shape.width i = 1 → j-i ∈ s)

/-- Use the same proof at both orientations. Further pentagons are allowed. -/
def covers (cs : List (Template n k)) (s : Finset (Index n)) :=
  cs.any fun c => c.reads s || c.mirror.reads s

def complete (cs : List (Template n k)) (m : ℕ) :=
  decide (∀ s ∈ (Finset.univ : Finset (Index n)).powersetCard m, covers cs s = true)

theorem choose {cs : List (Template n k)} {m : ℕ} (yes : complete cs m)
    {s : Finset (Index n)} (many : m ≤ s.card) :
    ∃ C : Template n k, ∃ j : Index n, ∀ i, C.shape.width i = 1 → j-i ∈ s := by
  obtain ⟨u,sub,size⟩ := Finset.exists_subset_card_eq many
  have found := of_decide_eq_true yes u
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,size⟩)
  obtain ⟨c,_,b⟩ := List.any_eq_true.mp found
  have put (C : Template n k) (e : C.reads u) :
      ∃ j : Index n, ∀ i, C.shape.width i = 1 → j-i ∈ s := by
    obtain ⟨j,h⟩ := of_decide_eq_true e
    exact ⟨j,fun i t => sub (h i t)⟩
  rcases Bool.or_eq_true _ _ |>.mp b with h|h
  · exact ⟨c,put c h⟩
  exact ⟨c.mirror,put _ h⟩

include geo
omit [Fintype W] in
theorem recognise [Finite W] {cs : List (Template n k)} {m : ℕ} (yes : complete cs m)
    (d : G.Dart) (num : G.degree d.fst = n + 5)
    (lone : ¬Touch G d.fst) (many : m ≤ (rim_fives G d.fst).card) : FitsRim R d.fst := by
  let f (i : Index n) := G.degree (petal R d i) = 5
  have rim : (Finset.univ.filter f).card = (rim_fives G d.fst).card := by
    let c (v) : ℕ := if G.degree v = 5 then 1 else 0
    have read := sum_petals d num geo.cyclic c
    unfold c at read
    rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one] at read
    exact read.symm
  obtain ⟨C,j,h⟩ := choose yes (many.trans_eq rim.symm)
  refine fit_rim geo C.numbered C.win d num ?_ j h
  intro i
  have := geo.minimum_degree (petal R d i)
  have bound : G.degree (petal R d i) ≤ 6 :=
    le_of_not_gt fun b => lone ⟨_,petal_adjacent R d _,b⟩
  omega

theorem limit {cs : List (Template n k)} {m : ℕ} (yes : complete cs m)
    (h : LastRules R) (high : 7 ≤ G.degree a) (num : G.degree a = n + 5)
    (lone : ¬Touch G a) : (rim_fives G a).card < m := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  exact lt_of_not_ge fun bad =>
    h.bad a high lone (recognise geo yes (⟨(a,x),e⟩ : G.Dart) num lone bad)

end Template
end Incidence

end
end FourColor.Augment.Local.Straight.Surround
