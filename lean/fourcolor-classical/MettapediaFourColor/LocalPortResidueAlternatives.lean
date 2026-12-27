import MettapediaFourColor.LocalPortResidueWindow

/-!
# Simultaneous alternatives for one integrated field

Use exactly the near-colouring supplied at the original edge.
For every initial name and every region containing one end there
is a maximal extension. If gain fails, all such extensions fail
in one of two ways.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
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

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}


open Junction.Opposite SphericalTurns



def Stuck (A : Face D → Prop) : Prop :=
  let T := sphereDual sphere
  let F := demands T A
  ∃ U, Tighten F (space T A) U ∧ Stable U F ∧
    ∀ B, Schedule U F B →
      (∃ i ∈ B, ∀ x ∈ U, x i = 0) ∨
      (∃ S ⊆ B, 9 ≤ S.card ∧ Block U S ∧ Cap U S ∧ ¬ PairMove U S)

include sphere g in
theorem all_projections (state : Narrow G r W) (fail : ¬ ∃ q, Better G r q)
    (start : Single G m.fst m.snd f) :
    ∃ p, atMark D p m ∧ p (left D m) = 0 ∧
      (∀ d, p (left D d) + p (outer D d) = f d.edge) ∧
      ∀ (R : Face D → Prop), R (left D m) → ∀ b,
        (∃ A, MaximalHere sphere p R b A) ∧
        ∀ A, MaximalHere sphere p R b A → Stuck sphere A := by
  obtain ⟨p,z,h,read⟩ := normalize (m := m) sphere g start
  refine ⟨p,h,z,read,?_⟩
  intro R inside b
  constructor
  · let A (x) := ¬ R x ∧ p x = b
    have agree : Agrees p R b A := fun _ off => and_iff_right off
    have apart : Apart (sphereDual sphere) A := by
      intro d i j
      rcases touches h (SideBit.link sphere d) (i.2.trans j.2.symm) with l|l
      · exact i.1 ((congrArg R l.symm).mp inside)
      exact j.1 ((congrArg R l.symm).mp inside)
    obtain ⟨B,hB,_⟩ := maximal_here sphere agree apart
    exact ⟨B,hB⟩
  intro A a
  unfold Stuck
  intro T F
  obtain ⟨U,t,s⟩ := stable_exists (space T A) F
  exact ⟨U,t,s,fun _ steps => core_or_zero sphere g state fail a.2.1 t s steps⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
