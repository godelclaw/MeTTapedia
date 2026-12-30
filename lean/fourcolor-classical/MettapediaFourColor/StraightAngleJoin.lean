import MettapediaFourColor.StraightAngleDart

/-!
# Checking both ends at a low edge
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable (d : G.Dart) (safe : Guards R)

omit [Fintype W] [G.LocallyFinite] in
theorem direct : places R d (0 : Index n) = d.snd := by
  simpa only [spoke_zero] using
    (show places R d (0 : Index n) = (spoke R d (0 : Index n)).snd from rfl)

omit [Fintype W] in
theorem start : rowTier R d (0 : Index n) = code d := by rw [rowTier,direct]; rfl

include geo
omit [Fintype W] in
theorem no_large [Finite W] (five : G.degree d.fst = 5)
    (none : 7 ∉ [farL R d, nearL R d, nearR R d, farR R d])
    (lo : code d ≠ 7) : ¬Touch G d.fst := by
  let _ := Fintype.ofFinite W
  obtain ⟨l,r,a,b⟩ := window_zero geo d (n := 0) five
  rw [l,r,a,b] at none
  let f : Index 0 → ℕ := rowTier R d
  have zero : tops f = 0 := by
    refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
    intro h
    fin_cases i
    · exact lo (by rw [← start (R := R) (n := 0) d]; exact h)
    · exact none (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl h.symm))))
    · exact none (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons.mpr (.inl h.symm)))))
    · exact none (List.mem_cons.mpr (.inl h.symm))
    exact none (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl h.symm)))
  rw [← large_iff,← read_tops geo d (n := 0) five,zero]
  exact Nat.lt_irrefl _

include safe

theorem side (six : G.degree d.fst = 6) (hex : code d = 6) :
    Side66 (farL R d) (nearL R d) (nearR R d) (farR R d) := by
  obtain ⟨l,r,a,b⟩ := window_zero geo d (n := 1) six
  rw [l,r,a,b]
  have z : rowTier R d (0 : Index 1) = 6 := (start d).trans hex
  constructor
  · rintro ⟨f,g,h⟩
    rcases opposed geo safe d six 3 f h with e|e
    · exact (by decide : (6:ℕ) ≠ 7) (g.symm.trans e)
    · exact (by decide : (6:ℕ) ≠ 7) (z.symm.trans e)
  · rintro ⟨f,g,h⟩
    rcases opposed geo safe d six 4 f h with e|e
    · exact (by decide : (6:ℕ) ≠ 7) (z.symm.trans e)
    · exact (by decide : (6:ℕ) ≠ 7) (g.symm.trans e)

theorem linked (five : G.degree d.fst = 5) (six : G.degree d.snd = 6) :
    Join56 (farL R d) (nearL R d) (nearR R d) (farR R d)
      (farL R d.symm) (farR R d.symm) := by
  have hi : code d = 6 := (tier_of (geo.minimum_degree d.snd)).2.1.mpr six
  have lo : code d.symm = 5 := (tier_of (geo.minimum_degree d.fst)).1.mpr five
  obtain ⟨l,r,a,b⟩ := window_zero geo d (n := 0) five
  obtain ⟨L,S,A,B⟩ := window_zero geo d.symm (n := 1) six
  rw [other geo] at L
  rw [back geo] at S
  have u : rowTier R d (0 : Index 0) = 6 := (start d).trans hi
  have z : rowTier R d.symm (0 : Index 1) = 5 := (start _).trans lo
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨j,k⟩
    exact (by decide : (6:ℕ) ≠ 7) (u.symm.trans
      (across geo safe d five 3 (l.symm.trans j) (r.symm.trans k)))
  · intro h
    have sole : BareFive G d.fst :=
      ⟨five, no_large geo d five h (by omega)⟩
    have w := Balance.bare_place geo safe d.symm six 5
    change Balance.bare G (places R d.symm (0 : Index 1)) ≤ _ at w
    rw [direct,Balance.bare,ite_eq_left (show BareFive G d.symm.snd from sole)] at w
    unfold Balance.possibleBare at w
    split at w
    · rename_i good
      exact ⟨S.trans good.2.2.1,L.trans good.2.1,fun eq => good.2.2.2.1 (A.symm.trans eq),
        fun eq => good.2.2.2.2 (B.symm.trans eq)⟩
    · omega
  · rintro ⟨p,h,t⟩
    exact no_bends geo safe d.symm six 3 (A.symm.trans p) (S.symm.trans t)
      (.inr ⟨L.symm.trans h,z⟩)
  · rintro ⟨p,h,t⟩
    exact no_bends geo safe d.symm six 4 (L.symm.trans p) (B.symm.trans t)
      (.inl ⟨z,S.symm.trans h⟩)

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
