import MettapediaFourColor.StraightPolePrivate

/-!
# Two large faces can share at most two pentagons
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

variable (cov : Covered G) (only : Only G v w)
include geo cov only

theorem shared_nonedge (vp : G.Adj v p) (wp : G.Adj w p)
    (dp : G.degree p = 5) : ¬G.Adj v w := by
  intro vw
  obtain ⟨z,pz,vz,wz,zv,zw⟩ := far_side geo dp vp vw wp.symm
  by_cases low : G.degree z ≤ 6
  · obtain ⟨a,t,h⟩ := cov dp pz low
    have eq := only.2 a ⟨fun k => vz (k.symm ▸ t.symm),h,
      .cons vp (.cons pz (.cons t .nil)),by simp⟩
    exact wz (eq ▸ t.symm)
  exact zw (only.2 z ⟨zv.symm,Nat.lt_of_not_ge low,
    .cons vp (.cons pz .nil),by simp⟩)

theorem shared_two (shared : ∀ p ∈ rim_fives G v, G.Adj w p) :
    (rim_fives G v).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,u,t,s,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp h
  have adj {x} (m : x ∈ rim_fives G v) : G.Adj v x :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp m).1
  have da : G.degree a = 5 := (Finset.mem_filter.mp u).2
  have va := adj u
  have wa := shared a u
  have vw := shared_nonedge geo cov only va wa da
  have both {x} (m : x ∈ rim_fives G v) (ne : a ≠ x) : G.Adj a x :=
    (geo.four_cycle_chord _ _ _ _ va wa.symm (shared x m) (adj m).symm
      only.1.1 ne).resolve_left vw
  exact only.1.1 (unique_middle geo da va wa (both t ab) (both s ac) bc
    (adj t) (adj s) (shared b t) (shared c s))

omit only in
theorem single_price (noFork : ¬Fork G v) (sparse : Sparse G)
    (high : 7 ≤ G.degree v) (bad : ¬Seven G v) :
    (rim_fives G v).card + 6 ≤ G.degree v ∨
    (rim_fives G v).card ≤ 2 ∧
      ∃ w, PartnerOf G v w ∧ ∀ p ∈ rim_fives G v, G.Adj w p := by
  apply or_iff_not_imp_left.mpr
  intro pos
  obtain ⟨p,h⟩ := Finset.card_pos.mp (show 0 < (rim_fives G v).card by omega)
  obtain ⟨a,d⟩ := Finset.mem_filter.mp h
  obtain ⟨w,e⟩ := companion geo cov ((G.mem_neighborFinset _ _).mp a) d
  have single : Only G v w :=
    ⟨e,fun z t => Classical.byContradiction fun ne => noFork ⟨z,w,t,e,ne⟩⟩
  have shared (q) (m : q ∈ rim_fives G v) : G.Adj w q := by
    by_contra away
    obtain ⟨t,s⟩ := Finset.mem_filter.mp m
    have ap := private_apart geo cov single ((G.mem_neighborFinset _ _).mp t) s away
    have no : ¬Fan G v := fun f => noFork (fan_fork geo cov sparse high f)
    exact pos (private_price geo cov single ap no high bad)
  exact ⟨shared_two geo cov single shared,w,e,shared⟩

omit only in
theorem shared_or_private (pairs : PairedOnly G) (sparse : Sparse G)
    (high : 7 ≤ G.degree v) (bad : ¬Seven G v) :
    (rim_fives G v).card + 6 ≤ G.degree v ∨
    (rim_fives G v).card ≤ 2 ∧
      ∃ w, PartnerOf G v w ∧ ∀ p ∈ rim_fives G v, G.Adj w p :=
  single_price geo cov (pairs v high) sparse high bad

end
end FourColor.Augment.Local.Straight.Surround
