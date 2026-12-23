import MettapediaFourColor.LocalPortTravel

/-!
# Transport across neighbouring faces

A trajectory is a concatenation of single-face tours and changes of
orientation of the marked edge. Every leg retains a complete field.
The set of possible destinations is computed from one fixed start.
-/
namespace FourColor.Augment.Local.Port.Dual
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

inductive Leg (D : Data G) : Station G → Station G → Prop where
  | reverse (d : G.Dart) (f : Sym2 V → Ink) : Leg D (d,f) (d.symm,f)
  | around {d e : G.Dart} {f h : Sym2 V → Ink}
      (w : Tour D (left D d) (d,f) (e,h)) : Leg D (d,f) (e,h)

def Roam (D : Data G) := Relation.ReflTransGen (Leg D)

def Valid (z : Station G) := Opened G z.1.fst z.1.snd z.2

variable {z t : Station G}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem reverse_valid (v : Opened G m.fst m.snd f) :
    Opened G m.symm.fst m.symm.snd f := by
  refine ⟨v.edge.symm,fun i j e => ?_,fun i hi => v.sum i ⟨hi.2,hi.1⟩⟩
  rw [v.zero i j e]
  exact iff_of_eq (congrArg (s(i,j) = ·) Sym2.eq_swap)

theorem tour_valid (s : Valid z) (r : Tour D u z t) : Valid t := by
  induction r with
  | refl => exact s
  | tail _ e ih =>
    cases e with
    | along v =>
      obtain ⟨_,_,a⟩ := v
      exact a.opened ih
    | across v => exact v.2.1

theorem travel_valid (s : Valid z) (r : Roam D z t) : Valid t := by
  induction r with
  | refl => exact s
  | tail _ e ih =>
    cases e with
    | reverse => exact reverse_valid ih
    | around v => exact tour_valid ih v

def Hit (D : Data G) (z : Station G) (m : G.Dart) :=
  ∃ f, Roam D z (m,f)

def Reached (D : Data G) (z : Station G) (u : Face D) :=
  ∃ m : G.Dart, left D m = u ∧ Hit D z m

theorem Hit.reverse (h : Hit D z m) : Hit D z m.symm := by
  obtain ⟨f,w⟩ := h
  exact ⟨f,w.tail (.reverse m f)⟩

theorem Hit.reached (h : Hit D z m) : Reached D z (left D m) := ⟨m,rfl,h⟩

theorem Hit.across (h : Hit D z m) : Reached D z (outer D m) := h.reverse.reached

theorem Hit.next (w : Roam D z (m, f)) (b : Visit D (left D m) m f n) : Hit D z n := by
  obtain ⟨h,_,q⟩ := b
  exact ⟨h,w.tail (.around q)⟩

abbrev Short (D : Data G) (u : Face D) :=
  (rim D u).card = 5 ∨ (rim D u).card = 6

include sphere in
theorem spread (g : Geometry G) (s : Valid z) (a : Reached D z u)
    (small : Short D u) (at_m : left D m = u) (miss : ¬Hit D z m) :
    (rim D u).card = 6 ∧ ∀ n : G.Dart, left D n = u → n ≠ m → Hit D z n := by
  obtain ⟨d,rfl,f,w⟩ := a
  have v := travel_valid s w
  rcases small with small|small
  · exact False.elim (miss (Hit.next w (pentagon sphere g rfl v small at_m)))
  refine ⟨small,fun n h ne => ?_⟩
  have t := hexagon sphere g rfl v small at_m h ne
  exact Hit.next w (t.resolve_left (fun b => miss (Hit.next w b)))

include sphere in
theorem corner (g : Geometry G) (s : Valid z) (openSide : Reached D z (outer D m))
    (small : Short D (outer D m)) (miss : ¬Reached D z (left D m)) :
    (rim D (outer D m)).card = 6 ∧ Hit D z (spoke D m) ∧ Reached D z (outer D (advance D m)) := by
  obtain ⟨size,r⟩ := spread sphere g s openSide small (m := m.symm) rfl
    (fun h => miss h.across)
  have diff : (spoke D m).symm ≠ m.symm := by
    intro e
    have eq := congrArg (fun x : G.Dart => left D x.symm) e
    have t : left D (spoke D m) = left D m := eq
    exact outside sphere (advance_left m) ((beside m).symm.trans t)
  have v := (r _ (behind sphere g m) diff).reverse
  exact ⟨size,v,beside m ▸ v.reached⟩

end
end FourColor.Augment.Local.Port.Dual
