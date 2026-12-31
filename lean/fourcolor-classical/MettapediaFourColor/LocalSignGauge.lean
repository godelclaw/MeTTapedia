import MettapediaFourColor.LocalSignIncidence

/-!
# One orientation choice must fit every opening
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

def charge (c : Bool) : Quarter := if c then 2 else 0

def read (r : V → Bool) (f : Sym2 V → Ink) : Quarter := ∑ d : G.Dart,
  if r d.fst then turn (f (D.vertexRotation d).edge) (f d.edge)
    else turn (f d.edge) (f (D.vertexRotation d).edge)

def base (r : V → Bool) : Quarter := ∑ d : G.Dart, charge (r d.fst)

def tip (r : V → Bool) (v : V) : Quarter :=
  ∑ d : G.Dart, if d.fst = v then charge (r v) else 0

theorem twice (c : Bool) : charge c + charge c = 0 := by
  cases c <;> decide +kernel

omit [DecidableEq V] in
theorem base_twice (r : V → Bool) : base (G := G) r + base (G := G) r = 0 := by
  unfold base
  rw [← sum_add_distrib]
  exact sum_eq_zero fun _ _ => twice _

theorem tip_twice (r : V → Bool) (v : V) :
    tip (G := G) r v + tip (G := G) r v = 0 := by
  unfold tip
  rw [← sum_add_distrib]
  refine sum_eq_zero fun d _ => ?_
  split
  · exact twice _
  simp

private theorem calculate (a b : Quarter) (c : Bool) (u v : Prop) [Decidable u] [Decidable v]
    (diff : ¬ (u ∧ v)) (h : b = a + if u ∨ v then 0 else 2) :
    (if c then b else a) =
      a + charge c + (if u then charge c else 0) + (if v then charge c else 0) := by
  rw [h]
  have half : (2 : Quarter) + 2 = 0 := by decide +kernel
  cases c <;> by_cases i : u <;> by_cases j : v <;>
    simp [i,j,charge,add_assoc,half] at diff ⊢

include g in
theorem gauge {x y : V} {f : Sym2 V → Ink} (h : Single G x y f)
    (spin : swivel D) (r : V → Bool) :
    read D r f = total D f + base (G := G) r + tip (G := G) r x + tip (G := G) r y := by
  unfold read total base tip
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  have cover := calculate _ _ (r d.fst) (d.fst = x) (d.fst = y)
    (fun t => h.edge.ne (t.1.symm.trans t.2)) (reverse_at g spin h d)
  convert cover using 2
  all_goals split_ifs <;> grind

/-- All opening signs in any choice of local coordinates are the sum
of one common term and a correction at each end. -/
def Factors (G : SimpleGraph V) (w : V → V → Quarter) : Prop :=
  ∃ (b : Quarter) (t : V → Quarter), b + b = 0 ∧ (∀ i, t i + t i = 0) ∧
    ∀ i j, G.Adj i j → w i j = b + t i + t j

include sph g in
theorem common (r : V → Bool) : ∃ w, Factors G w ∧
    ∀ x y f, Single G x y f → read D r f = w x y := by
  refine ⟨fun i j => base (G := G) r + tip (G := G) r i + tip (G := G) r j,
    ⟨_,_,base_twice (G := G) r,tip_twice (G := G) r,fun _ _ _ => rfl⟩,?_⟩
  intro x y f h
  rw [gauge D g h (genuine D sph g),single D sph g h,zero_add]

end
end FourColor.Augment.Local.Sign
