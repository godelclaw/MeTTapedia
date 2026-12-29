import MettapediaFourColor.LocalPortLevyBudget

/-! # Filling isolated holes automatically pays their additional allowance -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
open Straight.Surround Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Plate
open Curvature.Seam (Heavy Tips)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {h p q x y z u v a b c e f j : W}
  [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}

variable [Fintype W] [DecidableEq W]

omit [G.LocallyFinite] in
theorem hole_iff : h ∈ holes G s ↔ h ∉ s ∧ ∀ i, G.Adj h i → i ∈ s := by
  simp only [holes, Finset.mem_filter,Finset.mem_compl,Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem,mem_spokesIn]
  exact and_congr_right' (forall_congr' fun x => by tauto)

include geo
theorem fill (join : Together G s) (a : t ⊆ holes G s) :
    Together G (s ∪ t) ∧ total G (s ∪ t) = total G s + 6 * (t.card : ℤ) := by
  induction t using Finset.induction_on with
  | empty => simp [join]
  | @insert x u n ih =>
    obtain ⟨m,sub⟩ := Finset.insert_subset_iff.mp a
    obtain ⟨out,all⟩ := hole_iff.mp m
    obtain ⟨prev,eq⟩ := ih sub
    have low := geo.minimum_degree x
    obtain ⟨y,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := x)).mp (by omega)
    have no : starts R (s ∪ u) x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p w
      obtain ⟨_,q,o,l⟩ := mem_starts.mp w
      exact l (Finset.mem_union.mpr (.inl (all _ o.2.1)))
    rw [Finset.union_insert]
    refine ⟨prev.attach (Finset.mem_union.mpr (.inl (all _ e))) e,?_⟩
    rw [Curvature.add geo (show x ∉ s ∪ u by simp [out,n]),no,eq,Finset.card_insert_of_notMem n,
      Finset.card_empty]
    omega

theorem filled_bound (join : Together G s) (connected : G.Preconnected) (e : Euler G)
    (n : s.Nonempty) : total G s + 6 * ((holes G s).card : ℤ) ≤ 12 := by
  obtain ⟨a,b⟩ := fill geo join (Finset.Subset.refl (holes G s))
  rw [← b]
  by_cases all : s ∪ holes G s = Finset.univ
  · rw [all,total]
    simp_rw [full geo]
    exact e.le
  exact (a.six geo connected (n.mono Finset.subset_union_left) all).trans (by decide)

def income (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (p : W) := ∑ h ∈ sᶜ, bill G s h p

theorem pool (e : Euler G) (sub : s ⊆ Fives G) (closed : Ray.Closed G s)
    (clear : Ray.Clear R s) (clean : Curvature.Seam.Clear R s)
    (avoid : ¬Ray.Row R s) (skip : ¬Broken R s) :
    72 + ∑ p ∈ s, income G s p ≤ 6 * (Fives G).card + 12 * (holes G s).card := by
  have t := Finset.sum_le_sum (s := sᶜ) fun h u =>
    budget geo sub closed clear clean avoid skip (Finset.mem_compl.mp u)
  have filter : (sᶜ.filter fun h => h ∈ holes G s) = holes G s := by
    ext x; simp [holes]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,filter,Finset.sum_const,smul_eq_mul] at t
  have rest := Finset.sum_le_sum_of_subset_of_nonneg (f := fun h => 6 * (G.degree h - 6))
    (Finset.subset_univ (sᶜ)) (fun _ _ _ => Nat.zero_le _)
  have a := Ray.capacity geo e
  rw [← Finset.mul_sum] at a
  rw [← Finset.mul_sum,← Finset.mul_sum] at rest
  unfold cost at t
  rw [Finset.sum_comm,← Finset.mul_sum] at t
  unfold income
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
