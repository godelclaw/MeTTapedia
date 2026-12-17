import MettapediaFourColor.LocalPolarDetour

/-! The same graph separates the neutral and one-spare-pair spatial models -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

open GoertzelV24TwoEdgeCutMinimality SimpleGraphDartRotation
open GoertzelV24SimpleGraphFaceDualConnectedness GoertzelV24CubicSmallBoundaryCycle

theorem width_path {v w : Actual (graph n)} (h : NeutralPath (localMoves n) v w) :
    NeutralPath (Width 24) v w := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨⟨E,⟨s,_⟩,cover⟩,l⟩ := step
    exact .tail ih ⟨⟨E,s,cover⟩,l⟩

theorem contrast (g : 12 ≤ n) (a : n % 12 = 1) :
    BridgelessSphericalCubicMapData (data n).toRotationSystem ∧
    CubicDualInternallySixConnected (graph n) ∧ TaitColorable (graph n) ∧
    value (origin n) = 2 ∧
    (∀ u, NeutralPath (Width 3) (origin n) u → value u = 2) ∧
    (∀ r, 2 * r < n + 2 → ∀ u, NeutralPath (Radius (graph n) r) (origin n) u → value u = 2) ∧
    ∃ z, value z = 0 ∧
      Leg (Width 4) (origin n) (launch a).play ∧
      value (launch a).play = 2 ∧
      NeutralPath (localMoves n) (launch a).play z ∧
      NeutralPath (Width 24) (origin n) z ∧
      Buffered (localMoves n) 1 (origin n) z := by
  let z := (march n (n+1) a (Ready.finish n)).play
  have move : NeutralPath (localMoves n) (launch a).play z := traverse a g (Ready.zero n)
  have old : value (launch a).play = 2 := active a (Ready.zero n) (Nat.zero_le _)
  have done : value z = 0 := finished a
  have t : TaitColorable (graph n) := by
    refine Augment.terminal (hasCubicIncidentEdgeTriples_of_degree_eq_three
      (geometry g).cubic) z.property ?_
    intro x h
    classical
    exact (Finset.card_pos.mpr
      (show (Finset.univ.filter (Free z.val.1)).Nonempty from
        ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)).ne' done
  have l := Edits.more (four a) (by decide : 4 ≤ 24)
  exact ⟨spherical g,six g,t,origin_rank n,immobile (geometry g),
    fun _ e => impossible (geometry g) e,z,done,four a,old,move,
    .head ⟨l,(old.trans (origin_rank n).symm).le⟩ (width_path move),
    _,(local_launch a g).trans (move.paid 1)⟩

theorem separation (r : ℕ) :
    ∃ n, BridgelessSphericalCubicMapData (data n).toRotationSystem ∧
      CubicDualInternallySixConnected (graph n) ∧ TaitColorable (graph n) ∧
      value (origin n) = 2 ∧
      (∀ u, NeutralPath (Radius (graph n) r) (origin n) u → value u = 2) ∧
      ∃ z, value z = 0 ∧ NeutralPath (Width 24) (origin n) z ∧
        Buffered (localMoves n) 1 (origin n) z := by
  let n := 12*r+13
  obtain ⟨s,c,t,h,_,l,z,d,_,_,_,w,f⟩ := contrast (n := n) (by unfold n; omega) (by unfold n; omega)
  exact ⟨n,s,c,t,h,l r (by unfold n; omega),z,d,w,f⟩

end
end FourColor.Augment.Local.Polar
