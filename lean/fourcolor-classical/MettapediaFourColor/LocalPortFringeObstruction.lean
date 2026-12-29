import MettapediaFourColor.LocalPortFringeBudget
import MettapediaFourColor.LocalPortFringeField

/-!
# A stalled exterior needs twelve degree-five vertices with no erased neighbour
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open FourColor.Augment.Local.Port.Height.Flood (Fives)

variable [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)

include geo
theorem seven (c : G.Preconnected) (n : s.Nonempty) (o : s ≠ Finset.univ)
    (many : ∀ i ∈ sᶜ, 4 ≤ (spokesIn G sᶜ i).card) : 7 ≤ (sᶜ).card := by
  obtain ⟨i,mi,x,ix,nx⟩ := exposed c n o
  have a := many x (Finset.mem_compl.mpr nx)
  obtain ⟨y,my⟩ := Finset.card_pos.mp (positive_runs geo
    (Finset.card_pos.mp (show 0 < (spokesIn G sᶜ x).card by omega))
    (by rw [compl_compl]; exact ⟨i,mem_spokesIn.mpr ⟨mi,ix.symm⟩⟩))
  obtain ⟨m,z,k,zout⟩ := mem_starts.mp my
  have b := many y m
  have along (j) (mj : j ∈ spokesIn G sᶜ x ∩ spokesIn G sᶜ y) : Corner R x j y := by
    obtain ⟨p,q⟩ := Finset.mem_inter.mp mj
    obtain ⟨h,e⟩ := mem_spokesIn.mp p
    rcases geo.triangle_facial _ _ _ k.1 (mem_spokesIn.mp q).2 e.symm with v|v
    · exact (zout (corner_right_unique v k ▸ h)).elim
    exact v
  have small : (spokesIn G sᶜ x ∩ spokesIn G sᶜ y).card ≤ 1 :=
    Finset.card_le_one.mpr fun _ e _ f => corner_left_unique (along _ e) (along _ f)
  have incl : spokesIn G sᶜ x ∪ spokesIn G sᶜ y ⊆ sᶜ := by
    intro j h
    rcases Finset.mem_union.mp h with l|l <;> exact (mem_spokesIn.mp l).1
  have := Finset.card_le_card incl
  have := Finset.card_union_add_card_inter (spokesIn G sᶜ x) (spokesIn G sᶜ y)
  omega

theorem credit (many : ∀ i ∈ sᶜ, 4 ≤ (spokesIn G sᶜ i).card)
    (neg : ∀ x ∈ edge G s, weight G sᶜ x < 0) :
    total G sᶜ + ∑ x ∈ sᶜ, ((starts R s x).card : ℤ) ≤ ((sᶜ ∩ tax G s).card : ℤ) := by
  have le (x) (mx : x ∈ sᶜ) : weight G sᶜ x + (starts R s x).card ≤
      if x ∈ tax G s then (1 : ℤ) else 0 := by
    by_cases m : (spokesIn G s x).Nonempty
    · have h := neg x (mem.mpr ⟨Finset.mem_compl.mp mx,m⟩)
      have deg := many x mx
      rw [measure geo,← same_runs geo] at h ⊢
      split <;> omega
    have z : starts R s x = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨i,hi⟩
      obtain ⟨e,_,v,_⟩ := mem_starts.mp hi
      exact m ⟨i,mem_spokesIn.mpr ⟨e,v.1⟩⟩
    rw [z,Finset.card_empty,Nat.cast_zero,add_zero]
    by_cases h : 0 < weight G sᶜ x
    · obtain ⟨d,l⟩ := positive_inside geo m h
      rw [ite_eq_left (show x ∈ tax G s from Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,m⟩)]
      exact l
    split <;> omega
  simpa [total,Finset.sum_add_distrib] using Finset.sum_le_sum le

theorem opening (c : G.Preconnected) (balance : Euler G) (o : s ≠ Finset.univ)
    (few : (tax G s).card < 12) : ∃ x ∉ s, (spokesIn G sᶜ x).card ≤ 3 ∨
      x ∈ edge G s ∧ 0 ≤ weight G sᶜ x := by
  by_contra fail
  have n : s.Nonempty := by
    by_contra z
    have none : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp z
    have eq : tax G s = Fives G := by
      ext
      simp [tax,Fives,none,Finset.Nonempty]
    rw [eq] at few
    exact few.not_ge (fives_of_euler geo balance)
  have many : ∀ i ∈ sᶜ, 4 ≤ (spokesIn G sᶜ i).card :=
    fun i m => Nat.le_of_not_gt fun h => fail ⟨i,Finset.mem_compl.mp m,.inl (by omega)⟩
  have neg : ∀ x ∈ edge G s, weight G sᶜ x < 0 :=
    fun x mx => lt_of_not_ge fun h => fail ⟨x,(mem.mp mx).1,.inr ⟨mx,h⟩⟩
  have a := credit geo many neg
  have b := debt geo c (seven geo c n o many)
    (fun i m => Finset.card_pos.mp (by have := many i m; omega))
  have all : total G Finset.univ = 12 := by
    unfold total
    simp_rw [full geo]
    exact balance
  have h := split geo s
  have cnt : (s ∩ tax G s).card + (sᶜ ∩ tax G s).card = (tax G s).card := by
    rw [Finset.inter_comm s,Finset.inter_comm sᶜ,← Finset.sdiff_eq_inter_compl,
      Finset.card_inter_add_card_sdiff]
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
