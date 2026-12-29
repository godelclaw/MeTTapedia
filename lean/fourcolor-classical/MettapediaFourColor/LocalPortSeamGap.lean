import MettapediaFourColor.LocalPortSeamView

/-!
# The two sides of an internal seam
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

def Heavy (G : SimpleGraph W) [G.LocallyFinite] (z u : W) :=
  8 ≤ G.degree u ∧ (8 ≤ G.degree z → G.degree u = 8 → ¬ Tips G u z)

/-- The gap is position zero. Positions one and two start a short
run of fives. Its first five shares another five with the gap. -/
structure Gaps (R : Data G) [G.LocallyFinite] (s : Finset W) : Prop where
  seven : ∀ {z} {r : Fin 7 → W}, G.degree z = 7 → RimAt R z r →
    r 0 ∉ s → r 1 ∈ s → r 2 ∈ s → r 5 ∈ s → r 6 ∈ s → Bump G (r 1) (r 0) → Heavy G z (r 0)
  eight : ∀ {z} {r : Fin 8 → W}, G.degree z = 8 → RimAt R z r →
    r 0 ∉ s → r 1 ∈ s → r 2 ∈ s → (∀ i, 4 ≤ i.val → r i ∈ s) →
      Bump G (r 1) (r 0) → Heavy G z (r 0)
  nine : ∀ {z} {r : Fin 9 → W}, G.degree z = 9 → RimAt R z r →
    r 0 ∉ s → r 1 ∈ s → r 2 ∈ s → (∀ i, 4 ≤ i.val → r i ∈ s) →
      Bump G (r 1) (r 0) → Heavy G z (r 0)

structure Clear (R : Data G) [G.LocallyFinite] (s : Finset W) : Prop where
  localGaps : Gaps R s
  reverse : Gaps (reflect R) s

include geo
theorem before (gaps : Gaps R s) (b : View R s z u p q v)
    (lo : 7 ≤ G.degree z) (hi : G.degree z ≤ 9)
    (n : (spokesIn G sᶜ z).card = 2) : Heavy G z u := by
  rcases (show G.degree z = 7 ∨ G.degree z = 8 ∨ G.degree z = 9 by omega) with d|d|d
  · obtain ⟨r,o,rfl,rfl,rfl,rfl⟩ := view_row geo b d
    have m := two_gaps o (by decide : 4 ≤ 7) b.prev b.next n
    exact gaps.seven d o b.prev b.first b.second (m 5 (by decide) (by decide))
      (m 6 (by decide) (by decide)) b.prior
  · obtain ⟨r,o,rfl,rfl,rfl,rfl⟩ := view_row geo b d
    exact gaps.eight d o b.prev b.first b.second
      (fun i a => two_gaps o (by decide) b.prev b.next n i
        (by rintro rfl; simp at a) (by rintro rfl; simp at a)) b.prior
  obtain ⟨r,o,rfl,rfl,rfl,rfl⟩ := view_row geo b d
  exact gaps.nine d o b.prev b.first b.second
    (fun i a => two_gaps o (by decide) b.prev b.next n i
      (by rintro rfl; simp at a) (by rintro rfl; simp at a)) b.prior

/-- With two intervals of two fives at a seven, one of the gaps has
only one vertex. -/
theorem one_side (clean : Clear R s) (b : View R s z u p q v) (dz : G.degree z = 7)
    (n : (spokesIn G sᶜ z).card = 3) (nr : (starts R s z).card = 2) :
    Heavy G z u ∨ Heavy G z v := by
  obtain ⟨r,o,rfl,rfl,rfl,rfl⟩ := view_row geo b dz
  have two (i j : Fin 7) (i0 : i ≠ 0) (i3 : i ≠ 3)
      (j0 : j ≠ 0) (j3 : j ≠ 3) (ij : i ≠ j) (mi : r i ∉ s) : r j ∈ s := by
    by_contra mj
    have sub : ({r 0,r 3,r i,r j} : Finset W) ⊆ spokesIn G sᶜ z := by
      intro w h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact mem_spokesIn.mpr ⟨Finset.mem_compl.mpr b.prev,o.spoke 0⟩
      · exact mem_spokesIn.mpr ⟨Finset.mem_compl.mpr b.next,o.spoke 3⟩
      · exact mem_spokesIn.mpr ⟨Finset.mem_compl.mpr mi,o.spoke i⟩
      exact mem_spokesIn.mpr ⟨Finset.mem_compl.mpr mj,o.spoke j⟩
    have le := Finset.card_le_card sub
    simp [n,o.dist.ne (by decide : (0 : Fin 7) ≠ 3),o.dist.ne i0.symm,o.dist.ne i3.symm,
      o.dist.ne j0.symm,o.dist.ne j3.symm,o.dist.ne ij] at le
  have centre : r 5 ∈ s := by
    by_contra no
    have sub : ({r 1,r 4,r 6} : Finset W) ⊆ starts R s z := by
      intro w h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact mem_starts.mpr ⟨b.first,_,b.left,b.prev⟩
      · exact mem_starts.mpr ⟨two 5 4 (by decide) (by decide) (by decide)
          (by decide) (by decide) no,_,o.order 3,b.next⟩
      exact mem_starts.mpr ⟨two 5 6 (by decide) (by decide) (by decide)
        (by decide) (by decide) no,_,o.order 5,no⟩
    have le := Finset.card_le_card sub
    simp [nr,o.dist.ne (by decide : (1 : Fin 7) ≠ 4),o.dist.ne (by decide : (1 : Fin 7) ≠ 6),
      o.dist.ne (by decide : (4 : Fin 7) ≠ 6)] at le
  by_cases last : r 6 ∈ s
  · exact .inl (clean.localGaps.seven dz o b.prev b.first b.second centre last b.prior)
  have a := two 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) last
  exact .inr (clean.reverse.seven dz (backRow o 3) b.next b.second b.first centre a b.later)

theorem free_edge (strip : Strip G s) (clean : Clear R s) (b : View R s z u p q v)
    (t : 6 ≤ G.degree z)
    (e : price R s z = 0) : G.degree z = 6 ∨
      (G.degree z ≤ 8 ∧ Heavy G z u ∧ Heavy G z v ∧
       (G.degree z = 8 → Tips G z u ∧ Tips G z v)) := by
  rcases t.eq_or_lt with d|d
  · exact .inl d.symm
  have h : (spokesIn G sᶜ z).card = 2 ∧ G.degree z ≤ 8 := by
    unfold price fee at e
    split_ifs at e <;> omega
  have k := before geo clean.localGaps b d (by omega) h.1
  have l := before (reflect_geo geo) clean.reverse (invert b) d (by omega) h.1
  exact .inr ⟨h.2,k,l,fun dz => ⟨left_tips geo strip b dz h.1,right_tips geo strip b dz h.1⟩⟩

theorem half_edge (clean : Clear R s) (b : View R s z u p q v) (e : price R s z = 1) :
    Heavy G z u ∨ Heavy G z v := by
  have h : ((spokesIn G sᶜ z).card = 3 ∧ (starts R s z).card = 2 ∧ G.degree z = 7) ∨
      ((spokesIn G sᶜ z).card = 2 ∧ G.degree z = 9) := by
    unfold price fee at e
    split_ifs at e <;> omega
  rcases h with ⟨n,k,t⟩|⟨n,t⟩
  · exact one_side geo clean b t n k
  exact .inl (before geo clean.localGaps b (by omega) (by omega) n)

theorem heavy_free (strip : Strip G s) (clean : Clear R s) (b : View R s z u p q v)
    (t : 6 ≤ G.degree z) (e : price R s z = 0) : ¬Heavy G u z ∧ ¬Heavy G v z := by
  rcases free_edge geo strip clean b t e with dz|⟨dz,a,c,f⟩
  · exact ⟨fun h => by have := h.1; omega,fun h => by have := h.1; omega⟩
  exact ⟨fun h => h.2 a.1 (dz.antisymm h.1) (f (dz.antisymm h.1)).1,
    fun h => h.2 c.1 (dz.antisymm h.1) (f (dz.antisymm h.1)).2⟩

theorem half_forces (clean : Clear R s) (b : View R s z u p q v)
    (e : price R s z = 1) (t : 8 ≤ G.degree z) : Heavy G z u ∧ Heavy G z v := by
  have d : (spokesIn G sᶜ z).card = 2 ∧ G.degree z = 9 := by
    unfold price fee at e
    split_ifs at e <;> omega
  exact ⟨before geo clean.localGaps b (by omega) (by omega) d.1,
    before (reflect_geo geo) clean.reverse (invert b) (by omega) (by omega) d.1⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
