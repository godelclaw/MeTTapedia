import MettapediaFourColor.LocalSignSupply

/-!
# Every exposed pair obeys a single phase law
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

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

def digit (i : Trit) : Quarter := if i = 0 then 0 else if i = 1 then 1 else -1

theorem turn_digit : ∀ a b, turn (dye a) (dye b) = digit (b - a) :=
  by decide +kernel

def phase (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Trit) : Quarter :=
  ∑ d : G.Dart, digit (x d.fst)

def CodeFits (G : SimpleGraph V) [DecidableRel G.Adj] (C : (V → Trit) → Prop) : Prop :=
  ∃ t : V → Quarter, (∀ v, t v + t v = 0) ∧
    ∀ x y, G.Adj x y → ∀ z, C z → only z x y → phase G z = (∑ i, t i) + t x + t y

omit [Fintype V] [DecidableRel G.Adj] in
theorem turn_hole (z : only (A.row f) i j) (v : V) :
    turn (zeroEdge f i j s(v,A.a v)) (zeroEdge f i j s(v,A.b v)) = digit (A.row f v) := by
  by_cases onTip : v = i ∨ v = j
  · have eq := (z v).mpr onTip
    have same := sub_eq_zero.mp eq
    rw [eq]
    unfold zeroEdge stain
    rw [same]
    split <;> split <;> simp [turn,digit]
  have n := not_or.mp onTip
  rw [away n,away n]
  exact turn_digit _ _

omit [DecidableEq V] in
include g in
theorem phase_law (ok : A.Fits) : CodeFits G A.image := by
  classical
  obtain ⟨t,two,law⟩ := ok
  refine ⟨t,two,?_⟩
  rintro i j e z ⟨u,h,rfl⟩ p
  rw [← law _ _ _ (punched g h p e)]
  exact Finset.sum_congr rfl fun d _ => (turn_hole p d.fst).symm

def Constraints (G : SimpleGraph V) [DecidableRel G.Adj] (C : (V → Trit) → Prop) : Prop :=
  (∀ x y, C x → C y → ∀ a b : Trit, C (fun i => a * x i + b * y i)) ∧
  (∀ z, C z → ∃ i j, i ≠ j ∧ z i = 0 ∧ z j = 0) ∧
  (∀ i j, G.Adj i j → ∃ z, C z ∧ only z i j) ∧
  CodeFits G C

omit [DecidableEq V] in
include g in
theorem constraints (ok : A.Fits) (nt : ¬ TaitColorable G)
    (openings : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : Constraints G A.image := by
  refine ⟨fun _ _ => combine,fun _ h => multiple g h nt,?_,phase_law g ok⟩
  intro i j ij
  obtain ⟨_,s⟩ := openings i j ij
  exact supply g A nt s

end
end FourColor.Augment.Local.Sign
