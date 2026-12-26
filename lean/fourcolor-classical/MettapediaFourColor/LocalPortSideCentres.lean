import MettapediaFourColor.LocalPortSideDecision
import MettapediaFourColor.LocalPortSideCompatible

/-!
# Choosing the large-face bits from centres

A centre set meets each large-large contact exactly once.
Mark the pentagons touching centres. Test the spacing of the
remaining corners on the uncoloured map. No colouring, path
order or compatible selection is input to this test.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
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

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

open Corners
variable {a : Face D → F2} {c : Face D → Ink}

variable {S : Face D → Prop}

def shadow (D : Data G) (S : Face D → Prop) (i : Face D) :=
  ∃ j, (dualGraph D).Adj i j ∧ S j

def Centres (D : Data G) (S : Face D → Prop) : Prop :=
  (∀ i, S i → Large D i) ∧
  (∀ ⦃i j⦄, (dualGraph D).Adj i j → Large D i → Large D j → (S i ↔ ¬S j)) ∧
  Spacing (lows D) (shadow D S)

def dark (S : Face D → Prop) (x : Face D) : F2 := if S x then 1 else 0

theorem fixed_dark (h : Centres D S) : Fixed D (dark S) := by
  intro i j e a b
  have iff := h.2.1 e a b
  unfold dark
  by_cases hj : S j <;> simp [iff,hj]

theorem outside_ok (S : Face D → Prop) (s : Tile (lows D)) :
    keep (shadow D S) s ⊆ options D (dark S) s := by
  intro i hi
  obtain ⟨ci,away⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hi).1
  refine Finset.mem_filter.mpr ⟨ci,1,fun j e _ => ?_⟩
  have n : ¬S j := fun sj => away ⟨_,e,sj⟩
  simp [dark,n]

include sphere g in
theorem centres_tait (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (h : Centres D S) : TaitColorable G := by
  apply supported_tait sphere g internal size all (fixed_dark h)
  intro cl
  exact ⟨_,outside_ok S,compatible (sparse sphere g internal.1 cl) h.2.2⟩

include sphere g in
theorem centred (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r W) (large : Large D x)
    (hub : ∀ ⦃i j⦄, (dualGraph D).Adj i j → Large D i → Large D j → i = x ∨ j = x)
    (spc : Spacing (lows D) (fun u => (dualGraph D).Adj u x)) :
    ∃ r', Better G r r' := by
  apply gain_of_tait g state
  apply centres_tait sphere g internal size all (S := fun t => t = x)
  refine ⟨by rintro _ rfl; exact large,?_,?_⟩
  · intro i j e a b
    exact ⟨fun h k => e.ne (h.trans k.symm),fun n => (hub e a b).resolve_right n⟩
  have eq : shadow D (fun t => t = x) = fun u => (dualGraph D).Adj u x := by
    funext u; simp [shadow]
  rw [eq]
  exact spc

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
