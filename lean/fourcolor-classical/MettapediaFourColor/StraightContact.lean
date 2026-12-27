import MettapediaFourColor.StraightFlanks
import MettapediaFourColor.StraightOpen

/-!
# Joining the two links at a five beside a six
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

open Fin.NatCast Port.Dual.Moment
variable {a y u v : V} [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R)
include geo

theorem back_five (five : G.degree a = 5) (first : G.Adj a y)
    (au : G.Adj a u) (yu : G.Adj y u) (av : G.Adj a v) (yv : G.Adj y v) (diff : u ≠ v) :
    ∃ z w, G.Adj a z ∧ G.Adj a w ∧ y ≠ z ∧ y ≠ w ∧ G.Adj v z ∧ G.Adj z w ∧
      G.Adj w u ∧ ∀ t, G.Adj a t → t = y ∨ t = u ∨ t = v ∨ t = z ∨ t = w := by
  obtain ⟨f,rim,rfl⟩ := RimAt.around geo five first
  obtain ⟨i,rfl⟩ := rim.covers au
  obtain ⟨j,rfl⟩ := rim.covers av
  have du := (rim_adj geo rim 0 i).mp yu
  have dv := (rim_adj geo rim 0 j).mp yv
  have two := (show ∀ x t : Fin 5, (0+1=x ∨ x+1=0) → (0+1=t ∨ t+1=0) → x ≠ t →
      (x=1 ∧ t=4) ∨ (x=4 ∧ t=1) by decide) i j du dv (fun h => diff (congrArg f h))
  rcases two with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨f 3,f 2,rim.spoke _,rim.spoke _,rim.dist.ne (by decide),rim.dist.ne (by decide),
      (rim_adj geo rim 4 3).mpr (by decide),(rim_adj geo rim 3 2).mpr (by decide),
      (rim_adj geo rim 2 1).mpr (by decide),?_⟩
    intro t h
    obtain ⟨k,rfl⟩ := rim.covers h
    fin_cases k <;> simp
  refine ⟨f 2,f 3,rim.spoke _,rim.spoke _,rim.dist.ne (by decide),rim.dist.ne (by decide),
    (rim_adj geo rim 1 2).mpr (by decide),(rim_adj geo rim 2 3).mpr (by decide),
    (rim_adj geo rim 3 4).mpr (by decide),?_⟩
  intro t h
  obtain ⟨k,rfl⟩ := rim.covers h
  fin_cases k <;> simp

theorem contact (five : G.degree a = 5) (six : G.degree y = 6) (edge : G.Adj a y) :
    ∃ s : Strip G 1, s.c 0 = a ∧ s.c 1 = y ∧ s.Seat := by
  obtain ⟨f,rim,rfl⟩ := RimAt.around geo six edge.symm
  have step (i j) := rim_adj geo rim i j
  have au := (step 0 1).mpr (by decide)
  have av := (step 0 5).mpr (by decide)
  have uj := (step 1 2).mpr (by decide)
  obtain ⟨z,w,az,aw,yz,yw,vz,zw,wu,back⟩ :=
    back_five geo five edge au (rim.spoke _) av (rim.spoke _) (rim.dist.ne (by decide))
  let s : Strip G 1 := {
    c := fun i => if i = 0 then f 0 else y
    l := fun i => if i = 0 then f 1 else f 2
    r := fun i => if i = 0 then f 5 else f 4
    z := z
    w := w
    last := f 3
    left := by
      intro i l
      interval_cases i
      · exact au
      exact rim.spoke 2
    right := by
      intro i l
      interval_cases i
      · exact av
      exact rim.spoke 4
    rail := by
      intro i l
      have : i = 0 := by omega
      subst i
      exact .inl uj
    gap := by
      intro i l
      interval_cases i
      · exact (step 1 5).not.mpr (by decide)
      exact (step 2 4).not.mpr (by decide)
    unique := by
      have apart (t) (l : t = f 0 ∨ t = f 1 ∨ t = f 5) (r : t = y ∨ t = f 2 ∨ t = f 4) :
          False := by
        rcases l with rfl|rfl|rfl <;> rcases r with r|r|r
        all_goals first | exact (rim.spoke _).ne r.symm | exact (rim.dist.ne (by decide)) r
      intro i l j r t p q
      interval_cases i <;> interval_cases j
      · rfl
      · exact (apart t p q).elim
      · exact (apart t q p).elim
      rfl
    outer := by
      intro i l
      interval_cases i
      · exact ⟨az.ne,aw.ne,rim.dist.ne (by decide)⟩
      exact ⟨yz,yw,(rim.spoke 3).ne⟩
    loose := by
      intro i l
      interval_cases i <;> exact ⟨rim.dist.ne (by decide),rim.dist.ne (by decide)⟩
    back := back
    step := by
      intro i l t e
      have : i = 0 := by omega
      subst i
      obtain ⟨k,rfl⟩ := rim.covers e
      fin_cases k <;> simp }
  exact ⟨s,rfl,rfl,edge,az,aw,rim.spoke 1,rim.spoke 5,rim.spoke 3,uj,
    (step 2 3).mpr (by decide),(step 3 4).mpr (by decide),(step 4 5).mpr (by decide),vz,zw,wu⟩

end
end FourColor.Augment.Local.Straight
