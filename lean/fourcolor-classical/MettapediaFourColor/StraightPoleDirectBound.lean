import MettapediaFourColor.StraightPoleStripSpace
import MettapediaFourColor.LocalPortTernaryPairedEight
import MettapediaFourColor.StraightPoleSolo
import MettapediaFourColor.StraightPoleHotCover

/-!
# At an isolated octagon, two pentagons cannot be consecutive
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

open Port.Dual.Moment ExceptionalCoreCollision BentStrip Fin.NatCast

variable (h : StripGuards R) {s e : W}
include geo h

theorem octagon_gap (d : G.Dart) (num : G.degree d.fst = 3+5)
    (i : Index 3) (f : G.degree (petal R d i) = 5)
    (j : G.degree (petal R d (i+1)) = 5) : False := by
  have high : 7 ≤ G.degree d.fst := by omega
  apply h.bad d.fst high
  apply fit_rim geo pairedEight_order pairedEight_repair d num _ (i+1)
  · intro l m
    have e : l = 0 ∨ l = 1 :=
      (by decide +kernel : ∀ k, pairedEight.width k = 1 → k = 0 ∨ k = 1) l m
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases e with rfl|rfl
    · rwa [sub_zero]
    rwa [add_sub_cancel_right]
  intro k
  have small : G.degree (petal R d k) ≤ 6 :=
    le_of_not_gt (fun e => h.sep.lone geo high ⟨_,petal_adjacent R d _,e⟩)
  have := geo.minimum_degree (petal R d k)
  omega

variable {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
include num

omit h in
theorem strip_skip_at (guard : StripSite R d.fst) (high : 7 ≤ G.degree d.fst) :
    SkipTwo (fun i : Index n => G.degree (petal R d i) = 5) := by
  let z : Index n → W := petal R d
  have near (i) : G.Adj d.fst (z i) := petal_adjacent R d i
  have edge (i) : G.Adj (z i) (z (i+1)) :=
    (petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial _ _).mpr (.inl rfl)
  intro i left right
  have ne : z i ≠ z (i+2) := by
    intro eq
    have u := steps (i+1)
    rw [add_sub_cancel_right,show i+1+1 = i+2 by abel] at u
    exact u (petal_injective R d geo.cyclic num eq)
  have r : G.Adj (z (i+1)) (z (i+2)) := by
    rw [show i+2 = i+1+1 by abel]
    exact edge _
  have small : G.degree (z (i+1)) ≤ 6 :=
    le_of_not_gt (fun e => guard.sep.lone geo high ⟨_,near _,e⟩)
  obtain ⟨_,_,diff,l,m,w,v⟩ := guard.guard high (near i) (near _) (near _) (edge i).symm r ne
    left small right
  exact diff ((guard.sep high m (near _).symm l).symm.trans (guard.sep high v (near _).symm w))

omit h in
theorem direct_bound_at (guard : StripSite R d.fst) (high : 7 ≤ G.degree d.fst) :
    (Finset.univ.filter fun i : Index n => G.degree (petal R d i) = 5).card + 6 ≤ n+5 := by
  let f (i : Index n) := G.degree (petal R d i) = 5
  have miss (t : n = 2) (i) (a : f i) (_ : f (i+1)) : False :=
    guard.bad high (single_seven (by omega) (guard.sep.lone geo high) (petal_adjacent R d i) a)
  by_contra! pos
  apply guard.bad high
  apply fit_hot geo
  refine ⟨d,n,rfl,num,?_,hot_of_positive f (strip_skip_at geo d num guard high) (by omega) miss pos⟩
  intro i
  have small : G.degree (petal R d i) ≤ 6 :=
    le_of_not_gt (fun e => guard.sep.lone geo high ⟨_,petal_adjacent R d _,e⟩)
  have := geo.minimum_degree (petal R d i)
  omega

theorem strip_skip (high : 7 ≤ G.degree d.fst) :
    SkipTwo (fun i : Index n => G.degree (petal R d i) = 5) :=
  strip_skip_at geo d num (h.site d.fst) high

theorem direct_bound (high : 7 ≤ G.degree d.fst) :
    (Finset.univ.filter fun i : Index n => G.degree (petal R d i) = 5).card + 6 ≤ n+5 :=
  direct_bound_at geo d num (h.site d.fst) high

end
end FourColor.Augment.Local.Straight.Surround
