import MettapediaFourColor.LocalPortAlternation

/-!
# Numbering a rim from a specified incidence

Use the full face permutation orbit. Two edges leading to the same
face would still occupy separate positions.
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

variable {k : ℕ} [NeZero k]

structure Cycle (D : Data G) (u : Face D) (d : Fin k → G.Dart) : Prop where
  mem : ∀ i, left D (d i) = u
  inj : Function.Injective d
  onto : ∀ m ∈ rim D u, ∃ i, d i = m
  next : ∀ i, advance D (d i) = d (i+1)

theorem index (s : left D m = u) (size : (rim D u).card = k) :
    ∃ d : Fin k → G.Dart, Cycle D u d ∧ d 0 = m := by
  let R := D.toRotationSystem
  have eq : rim D u = R.faceOrbit m := by
    rw [← s]
    exact orbitFaceDarts_dartOrbitFace_eq_faceOrbit _ _
  rw [eq] at size
  let e := finCongr size.symm
  let d : Fin k → G.Dart := faceOrbitDartAt R m ∘ e
  refine ⟨d,⟨?_,(faceOrbitDartAt_injective R m).comp e.injective,?_,?_⟩,?_⟩
  · intro i
    apply (on_rim _).mp
    rw [eq]
    exact faceOrbitDartAt_mem R m (e i)
  · intro j a
    rw [eq] at a
    obtain ⟨i,h⟩ := faceOrbitDartAt_surjective R m ⟨j,a⟩
    use e.symm i
    simp only [d,Function.comp_apply,Equiv.apply_symm_apply]
    exact congrArg Subtype.val h
  · intro i
    change R.phi ((R.phi ^ i.val) m) = (R.phi ^ (i+1).val) m
    rw [← Equiv.Perm.mul_apply,← pow_succ']
    apply ((phi_isCycleOn_faceOrbit R m).pow_apply_eq_pow_apply (R.mem_faceOrbit_self m)).mpr
    change (i.val+1) % (R.faceOrbit m).card = (i+1).val % (R.faceOrbit m).card
    rw [size,Nat.mod_eq_of_lt (i+1).isLt,Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  change (R.phi ^ (0:ℕ)) m = m
  rw [pow_zero]
  rfl

end
end FourColor.Augment.Local.Port.Dual
