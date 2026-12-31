import MettapediaFourColor.LocalSignCluster

/-!
# A simultaneous parity test on arbitrary sets of defects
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

def Coherent (A : Chart G) := ∀ f, Boundary G f 0 → A.score f = 0

variable (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)

include g sph in
theorem surface : ∃ A : Chart G, Coherent A ∧ ∀ i, around D i (A.a i) = A.b i := by
  classical
  have pos (i : V) : 0 < G.degree i := by
    have deg : G.degree i = 3 := (degree_instance_independent i _ _).trans (g.cubic i)
    rw [deg]
    decide
  choose a ha using fun i => (G.degree_pos_iff_exists_adj i).mp (pos i)
  let d (i : V) : G.Dart := ⟨(i,a i),ha i⟩
  let b (i : V) := (D.vertexRotation (d i)).snd
  have hb (i : V) : G.Adj i (b i) := by
    have e := (D.vertexRotation (d i)).adj
    rw [D.vertexRotation_fst] at e
    exact e
  let A : Chart G := ⟨a,b,ha,hb,fun i => genuine D sph g (d i)⟩
  have eq (i : V) : D.vertexRotation (A.first i) = A.second i :=
    Dart.ext _ _ (Prod.ext (D.vertexRotation_fst (d i)) rfl)
  refine ⟨A,fun f h => ?_,fun i => around_eq D (ha i)⟩
  rw [in_chart D sph g A h,← conserved D sph g h]
  exact sum_congr rfl fun u _ => by simp [Chart.reversals,eq]

def Covers (G : SimpleGraph V) (x : V → Trit) (M : Sym2 V → Bool) : Prop :=
  (∀ i j, G.Adj i j → M s(i,j) → x i = 0) ∧
  ∀ i j k l, G.Adj i j → G.Adj i k → G.Adj i l →
    j ≠ k → j ≠ l → k ≠ l → x i = 0 → (M s(i,j) ^^ M s(i,k) ^^ M s(i,l)) = true

def blank (f : Sym2 V → Trit) (M : Sym2 V → Bool) (e : Sym2 V) : Ink :=
  if M e then 0 else stain f e

private theorem blanks (a b c : Bool) (t : Trit) (h : (a ^^ b ^^ c) = true) :
    (if a then 0 else dye t) + ((if b then 0 else dye t) + (if c then 0 else dye t)) = 0 := by
  cases a <;> cases b <;> cases c <;> simp at h ⊢

variable {M : Sym2 V → Bool}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem unmarked (m : Covers G (A.row f) M) (e : G.Adj i j) (z : A.row f i ≠ 0) :
    blank f M s(i,j) = stain f s(i,j) := ite_eq_right (mt (m.1 _ _ e) z)

omit [DecidableEq V] in
include g in
theorem clear (s : Balanced G f) (m : Covers G (A.row f) M) :
    Boundary G (blank f M) 0 := by
  classical
  intro i a b c ia ib ic ab ac bc
  by_cases z : A.row f i = 0
  · unfold blank stain
    rw [flat g s z ia,flat g s z ib,flat g s z ic]
    exact blanks _ _ _ _ (m.2 i a b c ia ib ic ab ac bc z)
  rw [unmarked m ia z,unmarked m ib z,unmarked m ic z,
    ← amount_at g ia ib ic ab ac bc,reading g A s,ite_eq_right z]
  rfl

omit [DecidableEq V] in
include g in
/-- One local formula covers disjoint pairs, branching clusters and
any other zero set with an odd number of chosen incidences at each zero. -/
theorem phase_zero (p : Coherent A) {x : V → Trit} (h : A.image x) (m : Covers G x M) :
    phase G x = 0 := by
  obtain ⟨f,s,rfl⟩ := h
  rw [← p _ (clear g s m)]
  refine sum_congr rfl fun d _ => ?_
  by_cases z : A.row f d.fst = 0
  · rw [z]
    have same := sub_eq_zero.mp z
    unfold blank stain
    rw [same]
    split <;> split <;> simp [turn,digit]
  rw [unmarked m (A.left _) z,unmarked m (A.right _) z]
  exact (turn_digit _ _).symm

end
end FourColor.Augment.Local.Sign
