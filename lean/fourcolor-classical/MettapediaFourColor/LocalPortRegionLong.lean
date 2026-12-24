import MettapediaFourColor.LocalPortRegionOutside

/-!
# A restriction on every unsuccessful pentagon opening

An unsuccessful opening requires at least seven exits across every
separating union of complementary circuits. At either end a chord
uses up two vertices. In the absence of a chord, at least thirteen
exits are required. The argument applies to either matching.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Wall
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
variable {S : V → Prop} {d : K.Dart} {m : V} {R : V → V → V}

theorem chord_cost (t : Partner K F H i j) (apart : ¬ (K \ F).Reachable i j)
    (c : Chord K F i) :
    width K ((K \ F).Reachable i) + 2 ≤ (side ((K \ F).Reachable i)).card := by
  let T := side ((K \ F).Reachable i)
  obtain ⟨x,y,a,e,b⟩ := c
  have h := component t.symm apart
  have m : width K ((K \ F).Reachable i) ≤ ((T.erase x).erase y).card := by
    apply h.thin.count
    intro u v z w q
    have d := h.takes z w q
    rw [Finset.mem_erase,Finset.mem_erase,mem_side]
    exact ⟨by rintro rfl; exact q (t.first.unique e.symm d ▸ a),
      by rintro rfl; exact q (t.first.unique e d ▸ b),z⟩
  have r : x ∈ T := mem_side.mpr a
  have s : y ∈ T := mem_side.mpr b
  have h1 := Finset.card_pos.mpr (show (T.erase x).Nonempty from
    ⟨y,Finset.mem_erase.mpr ⟨e.ne.symm,s⟩⟩)
  rw [Finset.card_erase_of_mem (by simp [e.ne.symm,s]),Finset.card_erase_of_mem r] at m
  rw [Finset.card_erase_of_mem r] at h1
  change _ ≤ T.card
  omega

structure Long (K F : SimpleGraph V) [DecidableRel K.Adj] (i : V) : Prop where
  lower : 7 ≤ width K ((K \ F).Reachable i)
  shape : Chord K F i ∨ 13 ≤ width K ((K \ F).Reachable i)
  count : 9 ≤ (side ((K \ F).Reachable i)).card

include sphere g in
theorem obstruction (internal : CubicDualInternallySixConnected K) (five : Cap.Five K i j)
    (t : Partner K F H i j) (low : ∀ T, Isolated K F i j T → 7 ≤ width K T)
    (a : ¬ Belt.Success K F) : Long K F i := by
  have n : ¬ (K \ F).Reachable i j := fun b => a ⟨_,_,_,t,.here b⟩
  have m : ¬ (K \ H).Reachable i j := fun b => a ⟨_,_,_,t,.step t (.here b)⟩
  have h := component t.symm n
  have l := low _ h
  by_cases c : Chord K F i
  · have size := chord_cost t n c
    exact ⟨l,.inl c,by omega⟩
  have big : 13 ≤ width K ((K \ F).Reachable i) := by
    by_contra! small
    obtain ⟨_,s⟩ := (Cap.wall_circuit g t.first i).potential D sphere g
    obtain ⟨_,z⟩ := (Cap.wall_circuit g t.second i).potential D sphere g
    have r := around_rho D sphere g
    exact a (five.exchange_of_disjoint g t (avoid g r s z t
      (uniform g internal t r s n low small c) m))
  have hi := h.thin.count (T := side ((K \ F).Reachable i)) (fun _ _ z _ _ => mem_side.mpr z)
  exact ⟨l,.inr big,by omega⟩

include sphere g in
theorem both (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (u : Local.Rim K (around D) i j k l m) (t : Partner K F H i j)
    (a : ¬ Belt.Success K F) (b : ¬ Belt.Success K H) : Long K F i ∧ Long K F j := by
  have low (T : V → Prop) (h : Isolated K F i j T) : 7 ≤ width K T :=
    le_of_not_gt fun s => b (escape sphere g internal large u t.symm h s)
  have five : Cap.Five K i j := ⟨m,l,k,u.mi.symm,u.lm.symm,u.kl.symm,u.jk.symm⟩
  refine ⟨obstruction sphere g internal five t low a,
    obstruction sphere g internal five.rev t.rev (fun T h => ?_) a⟩
  exact (low _ h.rev).trans_eq (width_compl K T)

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
