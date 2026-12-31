import MettapediaFourColor.LocalSignGauge

/-!
# Transport around a chain of independently opened edges
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G)

/-- Each step may use a different assignment, even on a repeated edge.
The offset is paid once per step. -/
inductive Along (r : V → Bool) (b : Quarter) : V → V → Quarter → Prop
  | start (x : V) : Along r b x x 0
  | step {x y z : V} {q : Quarter} {f : Sym2 V → Ink}
      (p : Along r b x y q) (h : Single G y z f) : Along r b x z (q + (read D r f + b))

variable {D} {r : V → Bool} {b : Quarter} {x y z : V} {u v : Quarter}

omit [DecidableEq V] in
theorem Along.append (p : Along D r b x y u) (q : Along D r b y z v) :
    Along D r b x z (u+v) := by
  induction q with
  | start => rwa [add_zero]
  | step _ h ih => rw [← add_assoc]; exact ih.step h

omit [DecidableEq V] in
theorem Along.back (p : Along D r b x y u) : Along D r b y x u := by
  induction p with
  | start => exact .start _
  | step _ h ih =>
    have e := (Along.start (D := D) (r := r) (b := b) _).step h.swap
    rw [zero_add] at e
    rw [add_comm]
    exact e.append ih

omit [DecidableEq V] in
theorem exist_walk (D : Data G) (r : V → Bool) (b : Quarter)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (p : G.Reachable x y) :
    ∃ u, Along D r b x y u := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => exact ⟨_,.start _⟩
  | @cons i j k a w ih =>
    obtain ⟨f,h⟩ := all i j a
    obtain ⟨_,p⟩ := ih
    exact ⟨_,((Along.start i).step h).append p⟩

/-- An endpoint potential has order at most two. It records the
local reversal needed at that vertex in the chosen coordinates. -/
def Potential (D : Data G) (r : V → Bool) (b : Quarter) : Prop :=
  ∃ t : V → Quarter, (∀ i, t i + t i = 0) ∧
    ∀ i j f, Single G i j f → read D r f + b = t i + t j

def Consistent (D : Data G) (r : V → Bool) (b : Quarter) :=
  ∀ i q, Along D r b i i q → q = 0

omit [DecidableEq V] in
theorem transport {t : V → Quarter}
    (order : ∀ i, t i + t i = 0)
    (law : ∀ i j f, Single G i j f → read D r f + b = t i + t j)
    (p : Along D r b x y u) : u = t x + t y := by
  induction p with
  | start => exact (order _).symm
  | step _ h ih => rw [law _ _ _ h,ih,← add_assoc,add_assoc (t _),order,add_zero]

omit [DecidableEq V] in
theorem Potential.closes (ok : Potential D r b) : Consistent D r b := by
  obtain ⟨t,h,l⟩ := ok
  exact fun _ _ p => (transport h l p).trans (h _)

omit [DecidableEq V] in
theorem Consistent.potential (ok : Consistent D r b) (conn : G.Connected)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : Potential D r b := by
  obtain ⟨o⟩ := conn.nonempty
  choose t p using fun i => exist_walk D r b all (conn o i)
  have order (i) := ok o _ ((p i).append (p i).back)
  refine ⟨t,order,fun i j f h => ?_⟩
  have total := ok o _ (((p i).step h).append (p j).back)
  calc
    _ = (t i + (t i + (read D r f + b))) + (t j + t j) := by
        rw [← add_assoc (t i) (t i),order,order,zero_add,add_zero]
    _ = t i + ((t i + (read D r f + b)) + t j) + t j := by abel
    _ = _ := by rw [total,add_zero]

variable (D)
include sph g in
theorem spherical (r : V → Bool) : Consistent D r (base (G := G) r) := by
  apply Potential.closes
  refine ⟨tip (G := G) r,tip_twice (G := G) r,fun i j f h => ?_⟩
  rw [gauge D g h (genuine D sph g),single D sph g h,zero_add]
  rw [add_comm _ (base (G := G) r),← add_assoc,← add_assoc,base_twice,zero_add]

end
end FourColor.Augment.Local.Sign
