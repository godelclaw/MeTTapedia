import MettapediaFourColor.LocalPortRaySpan

/-! # An overloaded circle has all its gaps in three places -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {d : ℕ} [NeZero d] {W : Type} {G : SimpleGraph W} {R : Data G}
  {b c h p q t u v x y z : W} {s : Finset W} {r : Fin d → W}
variable {m : Fin d → Prop} {f : Fin d → ℕ} (a : Score m f)
include a

theorem triple (large : 2 * (d - 6) < ∑ i, f i) :
    ∃ x, m x ∧ m (x+1) ∧ m (x+2) := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < f i := by
    by_contra! h
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    omega
  obtain ⟨m0,h⟩ := a.paid _ hi
  rcases h with p|p
  · exact ⟨i,m0,p⟩
  refine ⟨i-2,p.2,?_,by rwa [sub_add_cancel]⟩
  have two : (2 : Fin d) = 1 + 1 := by
    simpa using Nat.cast_add (R := Fin d) 1 1
  rw [two,← sub_sub,sub_add_cancel]
  exact p.1

/-- Start the count at a paying triple. If the first and last
gaps are far apart they divide the circle into two intervals to
which the same simple bound applies. -/
theorem long (large : 2 * (d - 6) < ∑ i, f i) :
    ∃ z, ∀ i : Fin d, i.val + 3 < d → m (i+z) := by
  obtain ⟨x,n0,n1,n2⟩ := triple a large
  let gaps := (Finset.range d).filter fun j : ℕ => ¬m (x+j)
  by_cases some : gaps.Nonempty
  · let l := gaps.min' some
    let r := gaps.max' some
    obtain ⟨_,nl⟩ := Finset.mem_filter.mp (gaps.min'_mem some)
    obtain ⟨hr,nr⟩ := Finset.mem_filter.mp (gaps.max'_mem some)
    change ¬m (x + (l:Fin d)) at nl
    change ¬m (x + (r:Fin d)) at nr
    have dl : 3 ≤ l := by
      by_contra! h
      interval_cases l <;> simp_all only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat,
        not_true_eq_false]
    have dr : r < d := Finset.mem_range.mp hr
    have near : r ≤ l + 2 := by
      by_contra! far
      apply large.not_ge
      apply split a (x+l) (r-l) (by omega) (by omega) nl
      rwa [add_assoc, ← Nat.cast_add,show l + (r - l) = r by omega]
    refine ⟨x + ((r + 1:ℕ) : Fin d),?_⟩
    intro i u
    let j := r + 1 + i.val
    have eq : i + (x + ((r + 1:ℕ):Fin d)) = x + (j:Fin d) := by
      rw [add_comm, add_assoc]
      simp [j]
    rw [eq]
    by_contra no
    by_cases small : j < d
    · have h : j ∈ gaps := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,no⟩
      have z : j ≤ r := gaps.le_max' _ h
      unfold j at z
      omega
    have lt : j - d < l := by unfold j; omega
    have lt' : l < d := Finset.mem_range.mp (Finset.mem_filter.mp (gaps.min'_mem some)).1
    have cast : ((j-d:ℕ):Fin d) = j := by
      simpa using congrArg (fun n : ℕ => (n:Fin d)) (show (j-d)+d = j by omega)
    have h : j-d ∈ gaps := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt.trans lt'),by rwa [cast]⟩
    exact lt.not_ge (gaps.min'_le _ h)
  refine ⟨x,?_⟩
  intro i _
  by_contra no
  exact some ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
    by simpa [add_comm] using no⟩⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
