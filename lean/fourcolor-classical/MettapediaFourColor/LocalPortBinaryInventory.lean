import MettapediaFourColor.LocalPortBinaryDoubleTip
import MettapediaFourColor.LocalPortBinaryJointMass

/-!
# A common scale for all three restoration orders
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Restore
variable {K G : SimpleGraph W} {S T : Finset (W → Ink)} {z : Fin 6 → W} {w : Word 6}
  {x y t : W} {I : W → Prop}

open Wheel Wheel.Parallel Vertex.Exchange Vertex.Exchange.Star.Double
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast

variable [G.LocallyFinite] {R : Data G} [Finite W] (geo : WheelGeometricDomain.Data R)

attribute [local instance] Classical.propDecidable

/-- It suffices to separate the rim of each adjacent pair. -/
def Cuts (R : Data G) : Prop :=
  ∀ v, disk.Chart R v → Divides (disk.chartGraph G v) (v ∘ disk.rim)

def volume (S : Finset (W → Ink)) (K : SimpleGraph W) : ℤ := (keep K S).card

/-- The factor 3 measures the genuine overlap of the two single
vacancies. Each member has just one conflicting edge. -/
structure Balance (G : SimpleGraph W) (x y : W) (S : Finset (W → Ink)) (k : ℤ) : Prop where
  singles : volume S (holeAt G x) = 20 * k
  other : volume S (holeAt G y) = 20 * k
  pairs : volume S (away2 G x y) = 144 * k
  overlap : ((joint G x y S).card : ℤ) = 3 * k

omit [G.LocallyFinite] [Finite W] in
theorem joint_keep (G : SimpleGraph W) (x y : W) (S : Finset (W → Ink)) :
    joint G x y (keep (away2 G x y) S) = joint G x y S := by
  ext p
  simp only [joint_iff,mem]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun _ _ e => h.2.1 e.2.2⟩,h.2⟩⟩

omit [G.LocallyFinite] [Finite W] in
theorem Balance.unique {i j : ℤ} (l : Balance G x y S i) (r : Balance G x t S j) :
    i = j := by
  have eq := l.singles.symm.trans r.singles
  omega

variable (cuts : Cuts R)
include geo cuts

theorem balance (a : G.Adj x y) (l : G.degree x = 5) (r : G.degree y = 5)
    (cl : Moment.Closed H S) (sm : H ≤ away2 G x y)
    (miss : ∀ q ∈ S, ¬ Vertex.Proper G q) : ∃ k : ℤ, Balance G x y S k := by
  obtain ⟨v,h,rfl,rfl⟩ := Star.Double.read geo a l r
  have w := chart_window geo h (cuts _ h)
  have c := closed sm cl
  obtain ⟨u,m,A,B⟩ := w.split c (fun p hp => miss p (mem.mp hp).1)
  have j := w.both c m
  rw [joint_keep] at j
  rw [twice (sub _ _)] at A
  have d : away2 G (v 0) (v 1) ≤ holeAt G (v 0) := by
    rw [away2,swap]
    apply sub
  rw [twice d] at B
  have sz := m.size
  refine ⟨u / 8,?_⟩
  constructor <;> (try unfold volume) <;> omega

/-- The family S is the very same exterior for all orders. Any edges missing
already in H are restored as well. -/
theorem triangle (a : G.Adj x y) (l : G.degree x = 5) (r : G.degree y = 5)
    (b : G.Adj x t) (e : G.Adj y t) (s : G.degree t = 5)
    (cl : Moment.Closed H S) (sm : H ≤ holeAt (away2 G x y) t)
    (miss : ∀ q ∈ S, ¬ Vertex.Proper G q) :
    ∃ k : ℤ, Balance G x y S k ∧ volume S (holeAt (away2 G x y) t) = 464 * k := by
  obtain ⟨k,B⟩ := balance geo cuts a l r cl (sm.trans (sub _ _)) miss
  obtain ⟨v,h,rfl,rfl⟩ := Star.Double.read geo a l r
  obtain ⟨u,p,q⟩ := third geo h (cuts _ h) b e s (closed sm cl)
    (fun p hp => miss p (mem.mp hp).1)
  rw [twice (sub _ _)] at q
  refine ⟨k,B,?_⟩
  have g := B.pairs
  unfold volume at *
  omega

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
