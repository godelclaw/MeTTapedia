import MettapediaFourColor.LocalPortHeightTen
import MettapediaFourColor.LocalPortMeshMatch

/-!
# A region containing just one old marked dart needs a new crossing
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Spread
open Fence FourColor.Augment.Local.Port.Dual
open Dual.Moment.Chamber.LowFaces Dual.Moment.Chamber.SideBit
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {p q : V → F2} {m d e : G.Dart} {n i j : ℕ} {u v : Face D}
  {A : Face D → Prop}

omit [DecidableEq V] in
theorem ticks (d : G.Dart) : d ∈ marked G (req G p) ↔ p d.fst = p d.snd := by
  simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h => h.2, fun h => ⟨d.adj,h⟩⟩

def take (D : Data G) (A : Face D → Prop) (d : G.Dart) : F2 :=
  if A (left D d) then 1 else 0

theorem transfer (D : Data G) (p : V → F2) (A : Face D → Prop) :
    ∑ d ∈ marked G (req G p), take D A d = ∑ d : G.Dart, take D A d := by
  let R := D.toRotationSystem
  have shift : (∑ d : G.Dart, take D A d * p d.snd) =
      ∑ d : G.Dart, take D A d * p d.fst := by
    refine Eq.trans ?_ (Equiv.sum_comp R.phi fun d : G.Dart => take D A d * p d.fst)
    apply Finset.sum_congr rfl
    intro d _
    have x : (R.phi d).fst = d.snd := D.vertexRotation_fst _
    have l : left D (R.phi d) = left D d := dartOrbitFace_phi_eq R d
    simp only [take,l,x]
  have change : (∑ d ∈ marked G (req G p), take D A d) =
      ∑ d : G.Dart, (take D A d + (take D A d * p d.fst + take D A d * p d.snd)) := by
    rw [marked,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    rw [if_congr (show (req G p).Adj d.fst d.snd ↔ p d.fst = p d.snd from
      ⟨fun h => h.2, fun e => ⟨d.adj,e⟩⟩) rfl rfl]
    exact (show ∀ x a b : F2, (if a=b then x else 0) = x + (x*a+x*b) by decide +kernel) _ _ _
  rw [change,Finset.sum_add_distrib,Finset.sum_add_distrib,shift,
    show ∀ a : F2, a+a = 0 by decide +kernel,add_zero]

theorem leaves (q : V → F2) (here : A (left D m))
    (alone : ∀ t ∈ marked G (req G p), A (left D t) ↔ t = m)
    (old : m ∈ marked G (req G p)) :
    ∃ t ∈ marked G (req G q), A (left D t) ∧ ¬ A (left D t.symm) := by
  have one : ∑ d ∈ marked G (req G p), take D A d = 1 := by
    rw [Finset.sum_eq_single_of_mem m old,take,ite_eq_left here]
    exact fun d h k => ite_eq_right (fun b => k ((alone d h).mp b))
  by_contra! h
  have zero : ∑ d ∈ marked G (req G q), take D A d = 0 := by
    have rev (t : G.Dart) (a : t ∈ marked G (req G q)) : t.symm ∈ marked G (req G q) :=
      (ticks _).mpr ((ticks t).mp a).symm
    apply Finset.sum_involution (fun t _ => t.symm)
    · intro t ht
      have z : A (left D t) ↔ A (left D t.symm) :=
        ⟨h t ht,fun b => h _ (rev t ht) b⟩
      simp only [take,z,show ∀ x : F2, x+x = 0 by decide +kernel]
    · intro t _ _ eq
      exact t.adj.ne (congrArg (fun z : G.Dart => z.snd) eq)
    · intro t _; exact t.symm_symm
    exact rev
  rw [transfer] at one zero
  exact one_ne_zero (one.symm.trans zero)

end Spread

end
end FourColor.Augment.Local.Port.Height
