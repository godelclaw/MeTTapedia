import MettapediaFourColor.LocalPortBarrierRim
import MettapediaFourColor.LocalPortBarrierHex

/-!
# The boundary of the union of two incident pentagons

Read the two five-step walks from opposite darts. Their first arms
at the same endpoint are distinct by the order of the rotation.
The middle vertices cannot coincide, since that would close a square.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

theorem face_five (D : Data K) (m : K.Dart)
    (len : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem m) = 5) :
    ∃ a b c, Local.Rim K (around D) m.snd a b c m.fst := by
  let R := D.toRotationSystem
  have stop : (R.phi ^ 5) m = m := by
    have t := (phi_isCycleOn_faceOrbit R m).pow_card_apply (R.mem_faceOrbit_self m)
    unfold ShortFaces.size at len
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at len
    rwa [len] at t
  let u := R.phi m
  let v := R.phi u
  let t := R.phi v
  let s := R.phi t
  have endAt : R.phi s = m := stop
  have fst : u.fst = m.snd := D.vertexRotation_fst _
  have f (i : K.Dart) : K.Adj i.fst (R.phi i).fst ∧
      around D (R.phi i).fst i.fst = (R.phi (R.phi i)).fst := next_corner D i
  have e : K.Adj s.fst (R.phi s).fst ∧
      around D (R.phi s).fst s.fst = (R.phi (R.phi s)).fst := f s
  rw [endAt] at e
  have l : around D s.fst t.fst = m.fst := endAt ▸ (f t).2
  rw [← fst]
  exact ⟨v.fst,t.fst,s.fst,(f u).1,(f v).1,(f t).1,e.1,(f m).1,
    (f m).2,(f u).2,(f v).2,l,e.2⟩

variable {a b c d e f : V} {R : V → V → V}

omit [DecidableEq V] in
include g in
theorem distinct_eight (r : Rho K R) (p : Local.Rim K R x a b c y)
    (q : Local.Rim K R y d e f x) :
    Function.Injective ![x,a,b,c,y,d,e,f] := by
  have af : a ≠ f := by
    intro eq
    have h := (r.three g p.mi.symm).1
    unfold back at h
    rw [p.ri,eq,q.rm] at h
    exact h rfl
  have dc : d ≠ c := by
    intro eq
    have h := (r.three g q.mi.symm).1
    unfold back at h
    rw [q.ri,eq,p.rm] at h
    exact h rfl
  have ad : a ≠ d := fun h => g.triangle p.mi p.ij (h.symm ▸ q.ij.symm)
  have ae : a ≠ e := fun h => g.triangle q.lm p.ij (h.symm ▸ q.kl)
  have bd : b ≠ d := fun h => g.triangle p.kl p.lm (h.symm ▸ q.ij)
  have bf : b ≠ f := fun h => g.triangle p.ij p.jk (h.symm ▸ q.lm)
  have ce : c ≠ e := fun h => g.triangle p.lm q.ij (h.symm ▸ q.jk)
  have cf : c ≠ f := fun h => g.triangle p.lm p.mi (h.symm ▸ q.lm.symm)
  have be : b ≠ e := fun h =>
    af (g.square p.ij p.jk (h.symm ▸ q.kl) q.lm (p.ik r))
  have nodup : [x,a,b,c,y,d,e,f].Nodup := by
    simp [p.ij.ne,p.jk.ne,p.kl.ne,p.lm.ne,p.mi.ne.symm,p.ik r,p.step.ik r,
      p.step.step.ik r,(p.step.step.step.ik r).symm,(p.step.step.step.step.ik r).symm,
      q.ij.ne,q.jk.ne,q.kl.ne,q.lm.ne.symm,q.ik r,q.step.ik r,
      (q.step.step.ik r).symm,(q.step.step.step.ik r).symm,q.step.step.step.step.ik r,
      af,dc.symm,ad,ae,bd,bf,ce,cf,be]
  have eq : ![x,a,b,c,y,d,e,f] = fun i : Fin 8 => [x,a,b,c,y,d,e,f].get i := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  exact List.nodup_iff_injective_get.mp nodup

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
