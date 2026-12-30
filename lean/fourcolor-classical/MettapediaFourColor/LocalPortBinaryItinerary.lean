import MettapediaFourColor.LocalPortBinaryAssembly

/-!
# Kempe moves with up to three neighbouring vacancies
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

omit [Finite W] [G.LocallyFinite] in
theorem triple_swap :
    holeAt (away2 G x y) t = holeAt (away2 G x t) y := by
  ext i j
  simp only [away2,holeAt,RimStep.remove,erase]
  tauto

def Touch (G : SimpleGraph W) [G.LocallyFinite] (x y : W) :=
  G.Adj x y ∧ G.degree x = 5 ∧ G.degree y = 5

/-- Only one pair, or a single triangle of fives, may be open.
The assignment must already be proper on the chosen exterior. -/
def Allowed (G : SimpleGraph W) [G.LocallyFinite] (K : SimpleGraph W) : Prop :=
  ∃ x y, Touch G x y ∧
    (K = away2 G x y ∨
      ∃ t, G.Adj x t ∧ G.Adj y t ∧ G.degree t = 5 ∧ K = holeAt (away2 G x y) t)

def Play (G : SimpleGraph W) [G.LocallyFinite] (p q : W → Ink) :=
  ∃ K, Allowed G K ∧ Vertex.Proper K p ∧ Vertex.Step K p q

abbrev Journey (G : SimpleGraph W) [G.LocallyFinite] := ReflTransGen (Play G)

def Sealed (G : SimpleGraph W) [G.LocallyFinite] (S : Finset (W → Ink)) :=
  (∀ K, Allowed G K → Coupled S K) ∧ (∀ q ∈ S, ¬ Vertex.Proper G q)

omit [Finite W] in
theorem journey (allowed : Allowed G K) (ok : Vertex.Proper K p) (e : Vertex.Route K p q) :
    Journey G p q := by
  induction e with
  | refl => exact .refl
  | tail h s ih => exact ih.tail ⟨_,allowed,Vertex.route_proper ok h,s⟩

theorem journey_family (p : W → Ink)
    (miss : ¬∃ r, Journey G p r ∧ Vertex.Proper G r) :
    ∃ S : Finset (W → Ink), Sealed G S ∧ ∀ q, q ∈ S ↔ Journey G p q := by
  classical
  let _ := Fintype.ofFinite W
  let S := Finset.univ.filter (Journey G p)
  have e (q) : q ∈ S ↔ Journey G p q := by simp [S]
  refine ⟨S,⟨?_,fun q h ok => miss ⟨_,(e q).mp h,ok⟩⟩,e⟩
  intro K a
  refine ⟨fun _ h => (mem.mp h).2,?_⟩
  intro q h r s
  obtain ⟨m,ok⟩ := mem.mp h
  exact mem.mpr ⟨(e r).mpr (((e q).mp m).tail ⟨K,a,ok,s⟩),Vertex.route_proper ok (.single s)⟩

variable (cuts : Cuts R)
include geo cuts

theorem Sealed.transport (h : Sealed G S) (a : Touch G x y) :
    Nonempty (Passage G S x y) ∧ ∃ k : ℤ, Balance G x y S k :=
  through geo cuts a.1 a.2.1 a.2.2 (h.1 _ ⟨x,y,a,.inl rfl⟩) h.2

theorem Sealed.corner (h : Sealed G S) (a : Touch G x y)
    (b : G.Adj x t) (e : G.Adj y t) (s : G.degree t = 5) :
    ∃ k : ℤ, Balance G x y S k ∧ volume S (holeAt (away2 G x y) t) = 464 * k :=
  across geo cuts a.1 a.2.1 a.2.2 b e s (h.1 _ ⟨x,y,a,.inr ⟨t,b,e,s,rfl⟩⟩) h.2

theorem Sealed.chain (h : Sealed G S) (steps : ReflTransGen (Touch G) x y) :
    ∃ e : Pocket G S x ≃ Pocket G S y, ∀ p : Pocket G S x, Journey G p.val (e p).val := by
  induction steps with
  | refl => exact ⟨Equiv.refl _,fun _ => .refl⟩
  | @tail u v _ a ih =>
    obtain ⟨e,route⟩ := ih
    obtain ⟨f⟩ := (h.transport geo cuts a).1
    refine ⟨e.trans f.send,fun p => (route p).trans ?_⟩
    have ok : Vertex.Proper (away2 G u v) (e p).val :=
      fun _ _ adj => (mem.mp (e p).property).2 ⟨adj.1,adj.2.1,adj.2.2.2.2⟩
    exact journey ⟨u,v,a,.inl rfl⟩ ok (f.path _)

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
