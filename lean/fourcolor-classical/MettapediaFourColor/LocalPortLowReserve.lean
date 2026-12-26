import MettapediaFourColor.LocalPortLowColour

/-!
# Reserving the fourth colour

The single colouring covers all pentagons together. It extends to
every face as soon as the remaining faces are pairwise nonadjacent.
The conclusion uses the original signs and the strict gain order.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.LowFaces
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

def palette : Fin 3 → Ink := ![(0,1),(1,0),(1,1)]

theorem distinct : ∀ i j, palette i = palette j → i = j := by decide +kernel

theorem avoids_zero : ∀ i, palette i ≠ 0 := by decide +kernel

def reserve (D : Data G) (c : (lows D).Coloring (Fin 3)) (x : Face D) : Ink :=
  if small D x then palette (c x) else 0

def Separated (D : Data G) : Prop :=
  ∀ m : G.Dart, small D (left D m) ∨ small D (outer D m)

include sphere in
theorem reserve_whole (c : (lows D).Coloring (Fin 3)) :
    whole D (reserve D c) ↔ Separated D := by
  constructor
  · intro proper l
    by_contra! h
    exact proper l (by simp only [reserve,ite_eq_right h.1,ite_eq_right h.2])
  intro sep l
  have adj := outside_link (D := D) (S := fun _ => False) (e := l) sphere (by simp)
  have cut := sep l
  unfold reserve
  split_ifs with a b b
  · exact fun eq => c.valid (show (lows D).Adj (left D l) (outer D l) from ⟨adj,a,b⟩)
      (distinct _ _ eq)
  · exact avoids_zero _
  · exact (avoids_zero _).symm
  exact False.elim (cut.elim a b)

include sphere g in
theorem separated_tait (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (sep : Separated D) : TaitColorable G := by
  by_contra no
  obtain ⟨c⟩ := three sphere g internal.1 (clear_of_failure sphere g internal size all no)
  exact no (Chamber.colour sphere g ((reserve_whole sphere c).mpr sep))

include sphere g in
theorem alternative (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r W) :
    (∃ r', Better G r r') ∨ (Clear D ∧ (lows D).Colorable 3 ∧
      ∃ m : G.Dart, 6 ≤ ShortFaces.size D.toRotationSystem (left D m) ∧
        6 ≤ ShortFaces.size D.toRotationSystem (outer D m)) := by
  by_cases win : TaitColorable G
  · exact .inl (gain_of_tait g state win)
  have cl := clear_of_failure sphere g internal size all win
  have notSep : ¬ Separated D := fun h => win (separated_tait sphere g internal size all h)
  unfold Separated small at notSep
  push Not at notSep
  obtain ⟨l,a,b⟩ := notSep
  have one := Contact.girth D sphere g (left D l)
  have two := Contact.girth D sphere g (outer D l)
  exact .inr ⟨cl,three sphere g internal.1 cl,l,by omega,by omega⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.LowFaces
