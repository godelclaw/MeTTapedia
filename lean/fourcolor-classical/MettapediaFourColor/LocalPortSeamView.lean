import MettapediaFourColor.LocalPortSeamBill
import MettapediaFourColor.StraightBranchReadAcross

/-!
# Reading a short interval between its two gaps
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s : Finset W} {h p q x y z u v a b c e f j : W}
  [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}


open Straight.Surround Straight.Surround.LeafPay
open Wheel.Parallel Wheel.Parallel.Plate Wheel.Parallel.Junction

structure View (R : Data G) [G.LocallyFinite] (s : Finset W) (z u p q v : W) : Prop where
  left : Corner R z p u
  pair : Corner R z q p
  right : Corner R z v q
  prev : u ∉ s
  first : p ∈ s
  second : q ∈ s
  next : v ∉ s
  prior : Bump G p u
  later : Bump G q v

omit [Fintype W] [DecidableEq W] in
theorem pair_member (b : View R s z u p q v) : p ∈ pairs R s z :=
  mem_pairs.mpr ⟨mem_starts.mpr ⟨b.first,_,b.left,b.prev⟩,
    _,b.second,b.pair,_,b.next,b.right⟩

omit [Fintype W] [DecidableEq W] in
theorem invert (b : View R s z u p q v) : View (reflect R) s z v q p u :=
  ⟨reflect_corner.mpr b.right,reflect_corner.mpr b.pair,reflect_corner.mpr b.left,
   b.next,b.second,b.first,b.prev,b.later,b.prior⟩

include geo
omit [Fintype W] [DecidableEq W] in
theorem view_row [Finite W] (b : View R s z u p q v) (deg : G.degree z = d) :
    ∃ r : Fin d → W, RimAt R z r ∧ r 0 = u ∧ r 1 = p ∧ r 2 = q ∧ r 3 = v := by
  obtain ⟨r,o,r0,r1⟩ := RimAt.start geo deg b.left
  have two : (1:Fin d) + 1 = 2 := by norm_num
  have three : (2:Fin d) + 1 = 3 := by norm_num
  have a : Corner R z (r 2) p := by simpa only [two,r1] using o.order 1
  have r2 := corner_left_unique a b.pair
  have e : Corner R z (r 3) q := by simpa only [three,r2] using o.order 2
  exact ⟨r,o,r0,r1,r2,corner_left_unique e b.right⟩

omit geo [G.LocallyFinite] in
theorem two_gaps (o : RimAt R z r) (num : 4 ≤ d)
    (u : r 0 ∉ s) (v : r 3 ∉ s) (n : (spokesIn G sᶜ z).card = 2)
    (i : Fin d) (a : i ≠ 0) (b : i ≠ 3) : r i ∈ s := by
  have sub : ({r 0,r 3} : Finset W) ⊆ spokesIn G sᶜ z := by
    intro w m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · exact mem_spokesIn.mpr ⟨Finset.mem_compl.mpr u,o.spoke 0⟩
    exact mem_spokesIn.mpr ⟨Finset.mem_compl.mpr v,o.spoke 3⟩
  have t : (0 : Fin d) ≠ 3 := by
    intro t
    have e := congrArg Fin.val t
    simp [Nat.mod_eq_of_lt num] at e
  have eq := Finset.eq_of_subset_of_card_le sub (by simp [n,o.dist.ne t])
  by_contra miss
  have havein : r i ∈ spokesIn G sᶜ z := mem_spokesIn.mpr ⟨Finset.mem_compl.mpr miss,o.spoke i⟩
  rw [← eq,Finset.mem_insert,Finset.mem_singleton] at havein
  exact havein.elim (o.dist.ne a) (o.dist.ne b)

theorem other_run (b : View R s z u p q v) (deg : G.degree z = d)
    (n : (spokesIn G sᶜ z).card = 2) :
    ∃ r : Fin d → W, RimAt R z r ∧ ∀ i, 4 ≤ i.val → r i ∈ s := by
  obtain ⟨r,o,h,_,_,e⟩ := view_row geo b deg
  have lo : 4 ≤ d := by have := geo.minimum_degree z; omega
  refine ⟨r,o,fun i a => two_gaps o lo (h.symm ▸ b.prev) (e.symm ▸ b.next) n i ?_ ?_⟩
  · intro l
    simp [l] at a
  intro l
  simp [l,Nat.mod_eq_of_lt lo] at a

/-- Both common neighbours of z and x have another five around x. -/
def Tips (G : SimpleGraph W) [G.LocallyFinite] (x z : W) :=
  ∀ t, G.Adj x t → G.Adj z t → Bump G t x

theorem left_tips (k : Strip G s) (b : View R s z u p q v)
    (dz : G.degree z = 8) (n : (spokesIn G sᶜ z).card = 2) : Tips G z u := by
  obtain ⟨r,o,h,j,_,e⟩ := view_row geo b dz
  have mark := two_gaps o (by decide : 4 ≤ 8) (h.symm ▸ b.prev) (e.symm ▸ b.next) n
  subst u
  intro w xw uw
  have both : w = r 1 ∨ w = r 7 :=
    EndCount.two_facets geo (o.spoke 0) (o.spoke 1) (o.edge geo.triangular 0)
      (o.spoke 7) (o.edge geo.triangular 7).symm (o.dist.ne (by decide)) xw uw
  rcases both with rfl|rfl
  · exact ⟨r 2,o.edge geo.triangular 1,o.spoke 2,k.five (mark 2 (by decide) (by decide))⟩
  exact ⟨r 6,(o.edge geo.triangular 6).symm,o.spoke 6,k.five (mark 6 (by decide) (by decide))⟩

theorem right_tips (k : Strip G s) (b : View R s z u p q v)
    (dz : G.degree z = 8) (n : (spokesIn G sᶜ z).card = 2) : Tips G z v :=
  left_tips (reflect_geo geo) k (invert b) dz n

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
