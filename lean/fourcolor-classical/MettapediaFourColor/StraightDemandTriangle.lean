import MettapediaFourColor.StraightDemandClique

/-!
# A clique of pentagons can meet its requests

The case of three uses the joint selection theorem. Independent
choices for its three edges would not justify the same conclusion.
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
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
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}
  {S T U : Finset W}

theorem offered (mp : p ∈ T) (paid : Offers G p h) : h ∈ accounts G T :=
  member.mpr ⟨paid.2,p,mp,.inl paid.1⟩

theorem single_account (cov : Covered G) (dp : G.degree p = 5) (mp : p ∈ T) :
    ∃ h, h ∈ accounts G T := by
  by_cases t : Touch G p
  · obtain ⟨h,ph,dh⟩ := t
    exact ⟨h,offered mp ⟨ph,dh⟩⟩
  obtain ⟨v,pv⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  have low : G.degree v ≤ 6 := by
    by_contra! high
    exact t ⟨v,pv,high⟩
  obtain ⟨h,vh,dh⟩ := cov dp pv low
  exact ⟨h,member.mpr ⟨dh,p,mp,.inr ⟨t,v,pv,vh⟩⟩⟩

include geo in
theorem triple_pay (low : ∀ p ∈ T, G.degree p = 5)
    (all : Complete G T) (select : Selection G)
    (mp : p ∈ T) (ma : a ∈ T) (mb : b ∈ T) (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b) :
    T.card ≤ budget G T := by
  classical
  have u := all mp ma pa
  have v := all mp mb pb
  have w := all ma mb ab
  have sub : T ⊆ ({p,a,b} : Finset W) := by
    intro q mq
    by_contra ng
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ng
    exact no_four geo (low p mp) u v w (all mp mq (Ne.symm ng.1))
      (all ma mq (Ne.symm ng.2.1)) (all mb mq (Ne.symm ng.2.2))
  have size := Finset.card_le_card sub
  simp [pa,pb,ab] at size
  obtain ⟨x,h,k,px,ah,bk,xh,hk,kx⟩ :=
    select (low p mp) (low a ma) (low b mb) u v w
  refine size.trans (three_units (offered mp px) (offered ma ah) (offered mb bk) xh hk kx ?_)
  by_contra! same
  obtain ⟨rfl,rfl⟩ := same
  exact no_four geo (low p mp) u v w px.1 ah.1 bk.1

include geo in
theorem clique_pay (low : ∀ p ∈ T, G.degree p = 5)
    (all : Complete G T) (one : Unique G) (select : Selection G)
    (covered : Covered G) : T.card ≤ budget G T := by
  classical
  by_cases ne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    simp
  obtain ⟨p,mp⟩ := ne
  by_cases pair : ∃ a ∈ T, p ≠ a
  swap
  · push Not at pair
    have sub : T ⊆ ({p} : Finset W) := fun x hx => Finset.mem_singleton.mpr (pair x hx).symm
    obtain ⟨h,hp⟩ := single_account covered (low p mp) mp
    have size := Finset.card_le_card sub
    rw [Finset.card_singleton] at size
    exact size.trans (one_unit hp)
  obtain ⟨a,ma,pa⟩ := pair
  by_cases triple : ∃ b ∈ T, p ≠ b ∧ a ≠ b
  · obtain ⟨b,mb,pb,ab⟩ := triple
    exact triple_pay geo low all select mp ma mb pa pb ab
  have sub : T ⊆ ({p,a} : Finset W) := by
    intro q mq
    by_contra ng
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ng
    exact triple ⟨q,mq,(Ne.symm ng.1),(Ne.symm ng.2)⟩
  have size := Finset.card_le_card sub
  simp [pa] at size
  obtain ⟨h,k,ph,ak,room⟩ := pay_two one (low p mp) (low a ma) (all mp ma pa)
    (covered (low a ma) (all mp ma pa).symm (by rw [low p mp]; decide))
    (covered (low p mp) (all mp ma pa) (by rw [low a ma]; decide))
  exact size.trans (two_units (offered mp ph) (offered ma ak) room)

def Conflict (G : SimpleGraph W) [G.LocallyFinite] (S : Finset W) :=
  ∃ h, 7 ≤ G.degree h ∧ G.degree h - 6 < (requests G S h).card ∧
    ∃ a ∈ S, ∃ b ∈ S, ReachHigh G a h ∧ ReachHigh G b h ∧ a ≠ b ∧ ¬G.Adj a b

include geo in
theorem Least.clash (s : Least G T) (safe : PairChecks R)
    (one : Unique G) (select : Selection G)
    (low : ∀ p ∈ T, G.degree p = 5) :
    Conflict G T := by
  by_contra no
  apply s.shortfall.not_ge
  apply clique_pay geo low _ one select safe.cov
  apply s.clique geo safe low
  intro h high a b ma mb ah bh ne
  by_contra far
  exact no ⟨h,high,s.over (member.mpr ⟨high,a,ma,ah⟩),a,ma,b,mb,ah,bh,ne,far⟩

omit [Fintype W] in
theorem Conflict.mono (hit : Conflict G T) (sub : T ⊆ S) : Conflict G S := by
  obtain ⟨h,high,full,a,ma,b,mb,ah,bh,ne,far⟩ := hit
  exact ⟨h,high,full.trans_le (Finset.card_le_card (Finset.filter_subset_filter _ sub)),
    a,sub ma,b,sub mb,ah,bh,ne,far⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
