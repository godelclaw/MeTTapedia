import MettapediaFourColor.LocalPortSeamLength

/-!
# The long side pays for a short side and any positive boundary weight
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


def Large (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :=
  ∀ ⦃x⦄, x ∉ s → (spokesIn G s x).Nonempty → 0 < weight G sᶜ x → 12 ≤ G.degree x

include geo
theorem beyond_pair (size : 9 ≤ d) (deg : G.degree x = d)
    (pair : (pairs R s x).Nonempty) (two : (spokesIn G sᶜ x).card = 2) :
    ∃ r : Fin d → W, RimAt R x r ∧ ∀ i, 4 ≤ i.val → r i ∈ s := by
  obtain ⟨p,hp⟩ := pair
  obtain ⟨a,q,_,b,v,w,c⟩ := mem_pairs.mp hp
  obtain ⟨_,u,f,n⟩ := mem_starts.mp a
  obtain ⟨r,o,r0,r1⟩ := RimAt.start geo deg f
  have t : Corner R x (r 2) p := by
    simpa only [show (1:Fin d) + 1 = 2 by norm_num,r1]
      using o.order 1
  have r2 := corner_left_unique t b
  have j : Corner R x (r 3) q := by
    simpa only [show (2:Fin d) + 1 = 3 by norm_num,r2]
      using o.order 2
  have r3 := corner_left_unique j c
  refine ⟨r,o,fun i a => two_gaps o (by omega) (r0.symm ▸ n) (r3.symm ▸ w) two i ?_ ?_⟩
  · intro l
    simp [l] at a
  intro l
  simp [l,Nat.mod_eq_of_lt (by omega : 3 < d)] at a

theorem pays (k : Strip G s) (shield : Shield G s) (clean : Clear R s)
    (tall : Large G s) (out : x ∉ s) (link : (spokesIn G s x).Nonempty) :
    2 * weight G sᶜ x + cost R s x ≤ receipt R s x := by
  by_cases extra : 0 < 2 * weight G sᶜ x + cost R s x
  · have : NeZero (G.degree x) := ⟨by have := geo.minimum_degree x; omega⟩
    rcases debt geo extra with ⟨pos,zero⟩|⟨two,nine,pair,b⟩
    · obtain ⟨r,o,m⟩ := first_run geo rfl link pos
      have size := tall out link pos
      have income := received geo k shield clean o (by omega)
      have deg := valence (G := G) s x
      have e := measure geo sᶜ x
      rw [← same_runs geo] at e
      by_cases contact : (spokesIn G sᶜ x).Nonempty
      · have portion := positive_runs geo link contact
        have atMost := positive_boundary geo link pos
        have count := window (r := r) (s := s) (l := 0) (u := (spokesIn G s x).card)
          (by omega) (fun i _ => m i)
        omega
      have none := Finset.not_nonempty_iff_eq_empty.mp contact
      have n : (spokesIn G sᶜ x).card = 0 := Finset.card_eq_zero.mpr none
      have count := all_windows (s := s) (r := r) (fun i => m i (by have := i.isLt; omega))
      omega
    obtain ⟨r,o,m⟩ := beyond_pair geo nine rfl pair two
    have income := received geo k shield clean o (by omega)
    have count := window (s := s) (r := r) (l := 4) le_rfl (fun i a _ => m i a)
    split at b <;> omega
  exact le_trans (le_of_not_gt extra) positive

omit [DecidableEq W] in
theorem proper_region (k : Strip G s) (n : s.Nonempty) : s ≠ Finset.univ := by
  obtain ⟨x,m⟩ := n
  obtain ⟨y,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := x)).mp (by rw [k.five m]; decide)
  obtain ⟨r,o,_⟩ := RimAt.around geo (k.five m) e
  rintro rfl
  exact k.free m (Finset.mem_univ _) (o.spoke 0) (o.spoke 1) (o.edge geo.triangular 0)
    (Finset.mem_univ _)

/-- Every exterior vertex touching the marked component has nonpositive
weight after transfers. Hence at least six pentagons are remote. -/
theorem six_remote (c : G.Preconnected) (balance : Euler G)
    (link : Together G s) (n : s.Nonempty) (k : Strip G s)
    (shield : Shield G s) (clean : Clear R s) (tall : Large G s) :
    6 ≤ (remote G s).card := by
  have item (x) (mx : x ∈ sᶜ) :
      2 * weight G sᶜ x + cost R s x ≤ receipt R s x +
        2 * (if x ∈ remote G s then (1:ℤ) else 0) := by
    have r := positive (R := R) (s := s) (h := x)
    have out := Finset.mem_compl.mp mx
    by_cases h : (spokesIn G s x).Nonempty
    · have l := pays geo k shield clean tall out h
      split <;> omega
    have none : pairs R s x = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨p,hp⟩
      exact h ⟨p,starts_sub _ _ _ (pairs_sub _ _ _ hp)⟩
    rw [cost,none,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero]
    by_cases pos : 0 < weight G sᶜ x
    · obtain ⟨d,v⟩ := positive_inside geo h pos
      have far : x ∈ remote G s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,out,d,h⟩
      rw [ite_eq_left far]
      omega
    split <;> omega
  have bill := Finset.sum_le_sum item
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    at bill
  have low := outside geo c balance link n (proper_region geo k n)
  have pay := accounting geo s
  have count : (∑ x ∈ sᶜ, (if x ∈ remote G s then (1:ℤ) else 0)) ≤ (remote G s).card := by
    simpa using Int.ofNat_le.mpr (Finset.card_le_card
      (Finset.inter_subset_right (s₁ := sᶜ) (s₂ := remote G s)))
  unfold total at low
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
