import MettapediaFourColor.FiveSixJointInduction

/-! A mixed ear obstruction consumes a definite number of actual darts.
After deletion the core uses m units of negative curvature and two
different neighbours have zero curvature. All others contribute at most one. -/
namespace FourColor.FewEarSize

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

theorem darts (geometry : Geometry R) :
    Nat.card R.D + 12 = 6 * Fintype.card V := by
  have eq := curvature R geometry
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_sum, sum_degrees] at eq
  rw [Nat.card_eq_fintype_card]
  simp only [nsmul_eq_mul] at eq
  omega

theorem child (geometry : Geometry R) (c v w : V) (m : ℕ)
    (arity : degree R c = m + 6) (low : ∀ x, x ≠ c → 5 ≤ degree R x)
    (cv : c ≠ v) (cw : c ≠ w) (vw : v ≠ w)
    (first : degree R v = 6) (second : degree R w = 6) :
    15 + m ≤ Fintype.card V := by
  have bound : (∑ x : V, (5 + (if x = c then m+1 else 0) +
      (if x = v then 1 else 0) + (if x = w then 1 else 0))) ≤ Fintype.card R.D := by
    rw [← sum_degrees]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : x = c
    · simp [h,cv,cw,arity]; omega
    by_cases i : x = v
    · simp [i,Ne.symm cv,vw,first]
    by_cases j : x = w
    · simp [j,Ne.symm cw,Ne.symm vw,second]
    simpa [h,i,j] using low x h
  simp [Finset.sum_add_distrib] at bound
  have eq := darts R geometry
  rw [Nat.card_eq_fintype_card] at eq
  omega

theorem lower (core : V) (geometry : Geometry R)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (terminal : NativeFewEarFrontier.Residual R core) :
    78 + 12 * (threes R core).card ≤ Nat.card R.D ∧ 90 ≤ Nat.card R.D := by
  obtain ⟨F,_,v,w,a,b,ne,hv,hw⟩ := terminal.child
  have cases := NativeFanSaturatedFrontier.remaining_cases R core geometry
    terminal.saturated.le terminal.front
  have bound := child F.map F.geometry (NativeTightEarBatch.marker R core F) v w
    (threes R core).card (NativeEarTriangleContinuation.core_degree R core remote F cases.2.2.2)
    (fun x hx => by
      rcases NativeTightEarBatch.outside_degrees R core geometry terminal.front.degrees
        remote terminal.front.isolated terminal.front.noShared F x hx with f | s <;> omega)
    a.ne b.ne ne hv hw
  have eq := darts F.map F.geometry
  have count := F.dart_count
  simp only [Nat.card_eq_fintype_card] at eq ⊢
  omega

end
end FourColor.FewEarSize
