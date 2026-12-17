import Mettapedia.Combinatorics.WitnessRigidity.LiftJoint

/-!
# Two choices as a pair of opposite values

The midpoint and the displacement of two increments are unique over
the ternary field. After centering, the unit test accepts exactly when
an affine function on the baseline graph equals one of two opposite
values. Their common magnitude is determined by the vertical slope.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {X I Z Y : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup X] [Module F X]
  [AddCommGroup Z] [Module F Z] [DecidableEq I]

theorem test_sign {q : X → Y} (quad : Quadratic q) (zero : q 0 = 0)
    (x u v : X) (base : q x = 0) :
    (q (x+u+v) = 0 ∨ q (x+u-v) = 0) ↔
      EitherSign (q u - polar q v v + polar q u x) (slope q v (x+u)) := by
  have eq : q (x+u+v) = q u - polar q v v + polar q u x + slope q v (x+u) := by
    rw [slope_value zero,sum_value zero,base,symmetric x u]
    abel
  have eq' : q (x+u-v) = q u - polar q v v + polar q u x - slope q v (x+u) := by
    rw [sub_eq_add_neg,sum_value zero,sum_value zero,base,quad.neg_value zero,
      quad.neg,symmetric x u,symmetric (x+u) v,slope]
    conv_lhs =>
      arg 1
      arg 2
      rw [show -q v + polar q v v = -q v - (polar q v v + polar q v v) by
        rw [twice,sub_neg_eq_add]]
    abel
  rw [eq,eq',add_eq_zero_iff_eq_neg,sub_eq_zero,EitherSign,or_comm]

def mid (f : Bool → Z) := -(f true + f false)
def offset (f : Bool → Z) := f false - f true

theorem endpoints (f : Bool → Z) :
    mid f + offset f = f true ∧ mid f - offset f = f false := by
  have e (x y : Z) : -(x+y)+(y-x) = x := by
    calc
      _ = -(x+x) := by abel
      _ = _ := by rw [twice,neg_neg]
  refine ⟨e ..,?_⟩
  rw [mid,offset,sub_eq_add_neg,neg_sub,add_comm (f true)]
  exact e ..

variable {q : Point I Z → Y} {h : Vec I → Z} {d : I → Bool → Z}

def testValue (q : Point I Z → Y) (h : Vec I → Z) (u v : Point I Z) (x : Vec I) :=
  q u - polar q v v + polar q u (graphPt h x)

def testSlope (q : Point I Z → Y) (h : Vec I → Z) (u v : Point I Z) (x : Vec I) :=
  slope q v (graphPt h x + u)

theorem Solves.sign_test (s : Solves q h d) (zero : q 0 = 0) (i : I) (x : Vec I) :
    let u := centre i (mid (d i))
    let v := vertical I Z (offset (d i))
    x i ≠ 0 ↔ EitherSign (testValue q h u v x) (testSlope q h u v x) := by
  dsimp only [testValue,testSlope]
  rw [← test_sign s.quad zero (graphPt h x) _ _ (s.base x)]
  have l : graphPt h x + centre i (mid (d i)) + vertical I Z (offset (d i)) =
      (x,Pi.single i 1,h x+d i true) := by
    simp [graphPt,centre,vertical,Prod.mk_add_mk,add_assoc,(endpoints (d i)).1]
  have r : graphPt h x + centre i (mid (d i)) - vertical I Z (offset (d i)) =
      (x,Pi.single i 1,h x+d i false) := by
    simp [graphPt,centre,vertical,Prod.mk_add_mk,Prod.mk_sub_mk,add_sub_assoc,(endpoints (d i)).2]
  rw [l,r]
  constructor
  · intro w
    obtain ⟨b,hb⟩ := s.unit x i w
    cases b
    · exact .inr hb
    exact .inl hb
  intro t bad
  have v : ∃ z, q (x,Pi.single i 1,z) = 0 := by
    rcases t with t|t <;> exact ⟨_,t⟩
  simpa using (s.exact ..).mp v i bad

end Mettapedia.Combinatorics.WitnessRigidity.Lift
