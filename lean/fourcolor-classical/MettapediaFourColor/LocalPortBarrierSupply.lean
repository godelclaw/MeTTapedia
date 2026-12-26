import MettapediaFourColor.LocalPortBarrierFrame

/-!
# Supply and the remaining parity obstruction

At every oriented hexagon the matching is available. If there is no
improvement, every choice leaves either an untouched odd circuit or
an odd return between the middle ends. In particular the finished
factor has at least two distinct odd components. Short contacts not
accounted for by this argument are between two pentagons.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
variable {z : V → F2} {U : Finset V} {Z : SimpleGraph V}

def Fails (Z : SimpleGraph V) (w : Fin 6 ↪ V) :=
  (∃ i, (∀ a, ¬ Z.Reachable i (w a)) ∧ ¬ EvenAt Z i) ∨
  ((paths Z w).Reachable (w 2) (w 3) ∧ ¬ EvenAt (paths Z w) (w 2))

def TwoOdd (L : SimpleGraph V) :=
  ∃ i j, ¬ L.Reachable i j ∧ ¬ EvenAt L i ∧ ¬ EvenAt L j

include g in
theorem failure (o : Opening K Z w) (state : Narrow K z U)
    (no : ¬ ∃ q, Better K z q) : Fails Z w ∧ TwoOdd (join Z w) := by
  have nr : ¬ Ready K (K \ join Z w) := by
    intro ok
    obtain ⟨a,b⟩ := (o.criterion g).mp ok
    exact no (o.gain g state a b)
  constructor
  · rw [o.criterion g] at nr
    by_cases c : ∀ i, (∀ a, ¬ Z.Reachable i (w a)) → EvenAt Z i
    · have h : ¬ ((paths Z w).Reachable (w 2) (w 3) → EvenAt (paths Z w) (w 2)) :=
        fun h => nr ⟨c,h⟩
      exact .inr (not_imp.mp h)
    obtain ⟨v,h⟩ := not_forall.mp c
    exact .inl ⟨v,not_imp.mp h⟩
  have other (i : V) := mt (ready_iff g o.sub o.two i).mpr nr
  obtain ⟨i,p⟩ := not_forall.mp (other (w 0))
  obtain ⟨j,q⟩ := not_forall.mp (other i)
  exact ⟨i,j,(not_imp.mp q).1,(not_imp.mp p).2,(not_imp.mp q).2⟩

include sphere g in
theorem supply (internal : CubicDualInternallySixConnected K) (m : K.Dart)
    (len : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem m) = 6) :
    ∃ w M, Ordered D m w ∧ Marked D w ∧ Exterior K M w ∧ Opening K (factor K M w) w := by
  obtain ⟨w,o,h⟩ := frame g sphere m len
  obtain ⟨M,a,b⟩ := h.supply g sphere internal
  exact ⟨w,M,o,h,a,b⟩

def Stuck (D : Data K) (m : K.Dart) :=
  ∃ w, Ordered D m w ∧ Marked D w ∧ (∃ M, Exterior K M w) ∧
    ∀ M, Exterior K M w → Opening K (factor K M w) w ∧
      Fails (factor K M w) w ∧ TwoOdd (join (factor K M w) w)

include sphere g in
theorem all_choices (internal : CubicDualInternallySixConnected K) (state : Narrow K z U)
    (no : ¬ ∃ q, Better K z q) (m : K.Dart)
    (len : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem m) = 6) :
    Stuck D m := by
  obtain ⟨w,M,o,h,t,_⟩ := supply g sphere internal m len
  refine ⟨w,o,h,⟨M,t⟩,?_⟩
  intro N v
  have a := v.opening g h.toHex
  exact ⟨a,failure g a state no⟩

include sphere g in
theorem contact_alternative (internal : CubicDualInternallySixConnected K)
    (state : Residual K (around D) z U) :
    (∃ q, Better K z q) ∨
    47 ≤ (Finset.univ.filter (fun m : K.Dart =>
      ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem m) = 5 ∧
      (ShortFaces.across D.toRotationSystem m = 5 ∨
      (ShortFaces.across D.toRotationSystem m = 6 ∧ Stuck D m.symm)))).card := by
  by_cases b : ∃ q, Better K z q
  · exact .inl b
  right
  let R := D.toRotationSystem
  apply le_trans (ShortFaces.short_darts R sphere (Contact.girth D sphere g))
  apply Finset.card_le_card
  intro m hm
  obtain ⟨_,five,hi⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,five,?_⟩
  have low : 5 ≤ ShortFaces.across R m := Contact.girth D sphere g _
  rcases low.eq_or_lt with e|e
  · exact .inl e.symm
  have six : ShortFaces.across R m = 6 := by omega
  exact .inr ⟨six,all_choices g sphere internal state.narrow b _ six⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
