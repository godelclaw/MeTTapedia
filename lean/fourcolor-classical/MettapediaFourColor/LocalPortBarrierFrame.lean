import MettapediaFourColor.LocalPortBarrierFactor

/-!
# Read the six positions from the actual facial rotation

Number the vertices by the targets of the first six darts, starting
at the marked dart from y to x. Distances one, two and three on the
rim are separated by looplessness, nonbacktracking and triangle freedom.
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

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
private theorem separate {x a b c d y : V}
    (xa : K.Adj x a) (ab : K.Adj a b) (bc : K.Adj b c)
    (cd : K.Adj c d) (dy : K.Adj d y) (yx : K.Adj y x)
    (xb : x ≠ b) (ac : a ≠ c) (bd : b ≠ d) (cy : c ≠ y) (dx : d ≠ x) (ya : y ≠ a)
    (xc : x ≠ c) (ad : a ≠ d) (by' : b ≠ y) :
    Function.Injective ![x,a,b,c,d,y] := by
  have nodup : [x,a,b,c,d,y].Nodup := by
    simp [xa.ne,ab.ne,bc.ne,cd.ne,dy.ne,yx.ne.symm,xb,ac,bd,cy,dx.symm,ya.symm,xc,ad,by']
  have eq : ![x,a,b,c,d,y] = fun i : Fin 6 => [x,a,b,c,d,y].get i := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  exact List.nodup_iff_injective_get.mp nodup

abbrev Ordered (D : Data K) (m : K.Dart) (w : Fin 6 ↪ V) :=
  ∀ i, w i = ((D.toRotationSystem.phi ^ i.val) m).snd

include sphere g in
theorem frame (m : K.Dart)
    (len : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem m) = 6) :
    ∃ w, Ordered D m w ∧ Marked D w := by
  let R := D.toRotationSystem
  have endAt : (R.phi ^ 6) m = m := by
    have t := (phi_isCycleOn_faceOrbit R m).pow_card_apply (R.mem_faceOrbit_self m)
    unfold ShortFaces.size at len
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at len
    rwa [len] at t
  let a := R.phi m
  let b := R.phi a
  let c := R.phi b
  let d := R.phi c
  let y := R.phi d
  have finish : R.phi y = m := endAt
  have fst (u : K.Dart) : (R.phi u).fst = u.snd := D.vertexRotation_fst _
  have last : m.fst = y.snd := by rw [← fst y,finish]
  have next (u : K.Dart) : K.Adj u.snd (R.phi u).snd := fst u ▸ (R.phi u).adj
  have diff (u : K.Dart) : u.snd ≠ (R.phi (R.phi u)).snd := by
    have t : around D (R.phi u).snd (R.phi u).fst = (R.phi (R.phi u)).snd :=
      around_eq D (R.phi u).adj.symm
    rw [fst] at t
    exact (around_rho D sphere g |>.away (next u).symm).symm.trans_eq t
  have opp (u : K.Dart) : u.snd ≠ (R.phi (R.phi (R.phi u))).snd :=
    fun e => g.triangle (next u) (next (R.phi u)) (e.symm ▸ next (R.phi (R.phi u)))
  have yx : K.Adj y.snd m.snd := last ▸ m.adj
  have dx : d.snd ≠ m.snd := (diff d).trans_eq (congrArg (fun u : K.Dart => u.snd) finish)
  have ya : y.snd ≠ a.snd := by
    have p := diff y
    rw [finish] at p
    exact p
  let w : Fin 6 ↪ V := ⟨![m.snd,a.snd,b.snd,c.snd,d.snd,y.snd],
    separate (next m) (next a) (next b) (next c) (next d) yx
      (diff m) (diff a) (diff b) (diff c) dx ya (opp m) (opp a) (opp b)⟩
  have step (u : K.Dart)
      (six : ShortFaces.size R (dartOrbitFace R u) = 6) :
      ShortFaces.size R (dartOrbitFace R (R.phi u)) = 6 := by
    rw [dartOrbitFace_phi_eq]
    exact six
  have ha := step m len
  have hb := step a ha
  have hc := step b hb
  have hd := step c hc
  refine ⟨w,?_,⟨⟨next m,next a,next b,next c,next d,yx⟩,
    ⟨b,fst a,rfl,hb⟩,⟨c,fst b,rfl,hc⟩,⟨d,fst c,rfl,hd⟩,⟨m,last,rfl,len⟩⟩⟩
  intro i
  fin_cases i <;> rfl

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
