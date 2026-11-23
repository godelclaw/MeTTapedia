import MettapediaFourColor.RotationStarArc

/-!
# A short outer lobe cannot have a single one-turn corner

The other vertices lose an interval of three turns to a removed wheel.
They have original degrees five or six. In a triangle, these turns give
a four-turn period. In a pentagon, propagating the actual face corners
gives a vertex of degree at most four. Only the indicated vertex is
allowed to lie outside the original degree profile.
-/
namespace FourColor.ShortOuterLobe

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} (R : Data G)

/-- The two actual darts are separated by the given number of rotations. -/
def Turn (n : ℕ) (v a b : V) : Prop :=
  ∃ (first : G.Adj v a) (last : G.Adj v b),
    (R.vertexRotation ^ n) ⟨(v,a),first⟩ = ⟨(v,b),last⟩

theorem Turn.trans {n m : ℕ} {v a b c : V}
    (first : Turn R n v a b) (last : Turn R m v b c) : Turn R (m + n) v a c := by
  obtain ⟨va,vb,start⟩ := first
  obtain ⟨_,vc,finish⟩ := last
  exact ⟨va,vc,by rw [pow_add,Perm.mul_apply,start,finish]⟩

theorem Turn.corner {v a b : V} (edge : Turn R 1 v a b) : Corner R v a b := by
  simpa only [Corner,Turn,pow_one] using edge

theorem of_corner {v a b : V} (edge : Corner R v a b) : Turn R 1 v a b := by
  simpa only [Corner,Turn,pow_one] using edge

theorem Turn.rotate [G.LocallyFinite] {v a b : V} (edge : Turn R 1 v a b) (tri : Triangular R) :
    Turn R 1 a b v := of_corner R (Corner.rotate R tri (edge.corner R))

private theorem Turn.target_eq {n : ℕ} {v a b c : V}
    (first : Turn R n v a b) (last : Turn R n v a c) : b = c := by
  obtain ⟨_,_,start⟩ := first
  obtain ⟨_,_,finish⟩ := last
  exact congrArg (fun d : G.Dart => d.snd) (start.symm.trans finish)

private theorem Turn.source_eq {n : ℕ} {v a b c : V}
    (first : Turn R n v a c) (last : Turn R n v b c) : a = b := by
  obtain ⟨_,_,start⟩ := first
  obtain ⟨_,_,finish⟩ := last
  have same := (R.vertexRotation ^ n).injective (start.trans finish.symm)
  exact congrArg (fun d : G.Dart => d.snd) same

private theorem Turn.split_two {v a b : V} (edge : Turn R 2 v a b) :
    ∃ c, Turn R 1 v a c ∧ Turn R 1 v c b := by
  obtain ⟨va,vb,read⟩ := edge
  let d := R.vertexRotation ⟨(v,a),va⟩
  have atV : d.fst = v := R.vertexRotation_fst _
  have vc : G.Adj v d.snd := atV ▸ d.adj
  have dart : (⟨(v,d.snd),vc⟩ : G.Dart) = d := by
    apply Dart.ext
    exact Prod.ext atV.symm rfl
  refine ⟨d.snd,⟨va,vc,?_⟩,⟨vc,vb,?_⟩⟩
  · rw [pow_one,dart]
  · rwa [pow_one,dart,← Perm.mul_apply,← pow_two]

variable [Finite V] [G.LocallyFinite] (cyclic : R.IsVertexwiseCyclic)

include cyclic in
private theorem Turn.complement {n m : ℕ} {v a b : V} (edge : Turn R n v a b)
    (count : m + n = G.degree v) : Turn R m v b a := by
  obtain ⟨va,vb,read⟩ := edge
  refine ⟨vb,va,?_⟩
  rw [← read,← Perm.mul_apply,← pow_add,count]
  exact FacialStarCompletion.pow_degree R cyclic (⟨(v,a),va⟩ : G.Dart)

include cyclic in
private theorem Turn.bound {n : ℕ} {v a : V} (edge : Turn R n v a a)
    (positive : 0 < n) : G.degree v ≤ n := by
  obtain ⟨va,_,closes⟩ := edge
  by_contra! small
  have bad := RotationStarArc.point_injective R (⟨(v,a),va⟩ : G.Dart) cyclic
    (p := n) (q := 0) small (by change 0 < G.degree v; omega)
    (congrArg (fun d : G.Dart => d.snd) closes)
  omega

variable (tri : Triangular R)

include cyclic tri in
theorem triangle {x a b : V} (atX : Turn R 1 x b a)
    (atA : Turn R 3 a b x) (lower : 5 ≤ G.degree a) : False := by
  have period := atA.trans R (atX.rotate R tri |>.rotate R tri)
  have := period.bound R cyclic (by decide)
  omega

include cyclic tri in
theorem triangle_of_last {x a b : V} (atX : Turn R 1 x b a)
    (atB : Turn R 3 b x a) (lower : 5 ≤ G.degree b) : False := by
  have period := atB.trans R (atX.rotate R tri)
  have := period.bound R cyclic (by decide)
  omega

include cyclic tri in
theorem quadrilateral_of_middle {x a b c hub : V} {m : ℕ} (atX : Turn R 1 x c a)
    (atA : Turn R 3 a b x) (atB : Turn R m b c a) (atC : Turn R 3 c x b)
    (middle : m ≤ 3)
    (degrees : ∀ v, v ≠ hub → 5 ≤ G.degree v)
    (away : ∀ v, G.Adj a v → v ≠ hub)
    (aDeg : G.degree a = 5 ∨ G.degree a = 6)
    (bLower : 5 ≤ G.degree b) (cDeg : G.degree c = 5 ∨ G.degree c = 6) : False := by
  have cax := atX.rotate R tri
  have axc := cax.rotate R tri
  have aFour := atA.trans R axc
  have cFour := cax.trans R atC
  rcases aDeg with aFive | aSix
  · have acb := aFour.complement R cyclic (show 1 + 4 = G.degree a by omega)
    have bac := acb.rotate R tri |>.rotate R tri
    have := (atB.trans R bac).bound R cyclic (by omega)
    omega
  · rcases cDeg with cFive | cSix
    · have cba := cFour.complement R cyclic (show 1 + 4 = G.degree c by omega)
      have bac := cba.rotate R tri
      have := (atB.trans R bac).bound R cyclic (by omega)
      omega
    · have acb := aFour.complement R cyclic (show 2 + 4 = G.degree a by omega)
      have cba := cFour.complement R cyclic (show 2 + 4 = G.degree c by omega)
      obtain ⟨w,acw,awb⟩ := acb.split_two R
      obtain ⟨u,cbu,cua⟩ := cba.split_two R
      have cwa := acw.rotate R tri
      have uw := cua.source_eq R cwa
      subst u
      have wac := cwa.rotate R tri
      have wba := awb.rotate R tri
      have wcb := cbu.rotate R tri |>.rotate R tri
      have low := ((wba.trans R wac).trans R wcb).bound R cyclic (by decide)
      obtain ⟨_,aw,_⟩ := acw
      have high := degrees w (away w aw)
      omega

include cyclic tri in
theorem quadrilateral {x a b c hub : V} (atX : Turn R 1 x c a)
    (atA : Turn R 3 a b x) (atB : Turn R 3 b c a) (atC : Turn R 3 c x b)
    (degrees : ∀ v, v ≠ hub → 5 ≤ G.degree v)
    (away : ∀ v, G.Adj a v → v ≠ hub)
    (aDeg : G.degree a = 5 ∨ G.degree a = 6)
    (bLower : 5 ≤ G.degree b) (cDeg : G.degree c = 5 ∨ G.degree c = 6) : False :=
  quadrilateral_of_middle R cyclic tri atX atA atB atC (by decide) degrees away aDeg bLower cDeg

include cyclic tri in
theorem pentagon {x a b c d hub : V}
    (atX : Turn R 1 x d a)
    (atA : Turn R 3 a b x) (atB : Turn R 3 b c a)
    (atC : Turn R 3 c d b) (atD : Turn R 3 d x c)
    (bc : b ≠ c)
    (degrees : ∀ v, v ≠ hub → G.degree v = 5 ∨ G.degree v = 6)
    (away : ∀ v, G.Adj a v ∨ G.Adj b v ∨ G.Adj c v ∨ G.Adj d v → v ≠ hub)
    (aDeg : G.degree a = 5 ∨ G.degree a = 6)
    (bDeg : G.degree b = 5 ∨ G.degree b = 6)
    (cDeg : G.degree c = 5 ∨ G.degree c = 6)
    (dDeg : G.degree d = 5 ∨ G.degree d = 6) : False := by
  have dax := atX.rotate R tri
  have axd := dax.rotate R tri
  have aFour := atA.trans R axd
  have dFour := dax.trans R atD
  rcases aDeg with aFive | aSix
  · have adb := aFour.complement R cyclic (show 1 + 4 = G.degree a by omega)
    have dba := adb.rotate R tri
    rcases dDeg with dFive | dSix
    · have dca := dFour.complement R cyclic (show 1 + 4 = G.degree d by omega)
      exact bc (dba.source_eq R dca)
    · have dca := dFour.complement R cyclic (show 2 + 4 = G.degree d by omega)
      obtain ⟨u,dcu,dua⟩ := dca.split_two R
      have ub := dua.source_eq R dba
      subst u
      have cbd := dcu.rotate R tri
      have := (atC.trans R cbd).bound R cyclic (by decide)
      omega
  · have adb := aFour.complement R cyclic (show 2 + 4 = G.degree a by omega)
    obtain ⟨w,adw,awb⟩ := adb.split_two R
    have dwa := adw.rotate R tri
    rcases dDeg with dFive | dSix
    · have dca := dFour.complement R cyclic (show 1 + 4 = G.degree d by omega)
      have wc := dwa.source_eq R dca
      subst w
      have bac := awb.rotate R tri |>.rotate R tri
      have := (atB.trans R bac).bound R cyclic (by decide)
      omega
    · have dca := dFour.complement R cyclic (show 2 + 4 = G.degree d by omega)
      obtain ⟨u,dcu,dua⟩ := dca.split_two R
      have uw := dua.source_eq R dwa
      subst u
      have wad := dwa.rotate R tri
      have wba := awb.rotate R tri
      have baw := wba.rotate R tri
      have cwd := dcu.rotate R tri
      have wdc := cwd.rotate R tri
      have bFour := atB.trans R baw
      have cFour := cwd.trans R atC
      rcases bDeg with bFive | bSix
      · have bwc := bFour.complement R cyclic (show 1 + 4 = G.degree b by omega)
        have wcb := bwc.rotate R tri
        have first := ((wba.trans R wad).trans R wdc).trans R wcb
        have low := first.bound R cyclic (by decide)
        obtain ⟨_,aw,_⟩ := adw
        have high := degrees w (away w (Or.inl aw))
        omega
      · have bwc := bFour.complement R cyclic (show 2 + 4 = G.degree b by omega)
        obtain ⟨u,bwu,buc⟩ := bwc.split_two R
        have ucb := buc.rotate R tri
        have cbu := ucb.rotate R tri
        rcases cDeg with cFive | cSix
        · have cbw := cFour.complement R cyclic (show 1 + 4 = G.degree c by omega)
          have uw := cbu.target_eq R cbw
          subst u
          have low := bwu.bound R cyclic (by decide)
          omega
        · have cbw := cFour.complement R cyclic (show 2 + 4 = G.degree c by omega)
          obtain ⟨t,cbt,ctw⟩ := cbw.split_two R
          have tu := cbt.target_eq R cbu
          subst t
          have ubw := bwu.rotate R tri |>.rotate R tri
          have uwc := ctw.rotate R tri
          have low := ((ucb.trans R ubw).trans R uwc).bound R cyclic (by decide)
          obtain ⟨_,bu,_⟩ := bwu
          have high := degrees u (away u (Or.inr (Or.inl bu)))
          omega

end
end FourColor.ShortOuterLobe
