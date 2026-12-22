import MettapediaFourColor.LocalLadderWord

/-! # Colour the two ladder rails with the same word

The left and right colours at a post leave just the required colour
for its middle port. At a tie the two rails request the same crossbar
colour. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def rename (b : Bool) (x : T) : T := if b then -x else x

def west (b : Bool) (x : X k) : T :=
  rename b (if x.val = 0 then 0 else inside false (at6 (x.val+1)))

def leave : Digit → T := ![1,0,0,0,0,1]

def eastInk (b : Bool) (x : X k) : T :=
  rename b (if x.val = 0 then 2 else leave (at6 (x.val+1)))

theorem post_rule (b : Bool) (x : X k) :
    west b x ≠ eastInk b x ∧ third (west b x) (eastInk b x) = caps b (at6 (mid x).val) := by
  simp only [west,eastInk,mid]
  by_cases z : x.val = 0
  · rw [z]
    cases b <;> decide +kernel
  rw [ite_eq_right z,ite_eq_right z]
  exact (show ∀ b i, rename b (inside false i) ≠ rename b (leave i) ∧
    third (rename b (inside false i)) (rename b (leave i)) = caps b i by decide +kernel) b _

theorem tie_rule (b : Bool) (y : Y k) :
    eastInk b (lo y) ≠ west b (hi y) := by
  simp only [eastInk,west,lo,hi,Nat.succ_ne_zero,ite_false]
  by_cases z : y.val = 0
  · rw [z]
    cases b <;> decide +kernel
  rw [ite_eq_right z,at6_add (y.val+1)]
  exact (show ∀ b i, rename b (leave i) ≠ rename b (inside false (i+1)) by decide +kernel) b _

def left : V k → T
  | .inl (t,j) => top t j
  | .inr (.inl (b,_,x)) => west b x
  | .inr (.inr (b,_,y)) => eastInk b (lo y)

def right : V k → T
  | .inl (t,j) => bottom t j
  | .inr (.inl (b,_,x)) => eastInk b x
  | .inr (.inr (b,_,y)) => west b (hi y)

def paint (v : V k) (i : T) : T :=
  if i = 0 then left v else if i = 1 then third (left v) (right v) else right v

theorem perm (v : V k) : Function.Bijective (paint v) := by
  have ne : left v ≠ right v := by
    rcases v with ⟨t,j⟩|⟨b,q,x⟩|⟨b,q,y⟩
    · exact distinct_ink _ _
    · exact (post_rule b x).1
    exact tie_rule b y
  have a := unique_third _ _ ne
  apply (Finite.injective_iff_bijective).mp
  intro i j
  fin_cases i <;> fin_cases j <;> simp [paint] <;> grind

theorem cap_ink (b : Bool) (j : I k) :
    paint (bar (endAt k b) j) (endSlot b) = caps b (at6 j.val) := by
  cases b <;> simp [paint,endAt,endSlot,bar,left,right,top,bottom,tint]

theorem socket_ink (b q : Bool) (i : J k) :
    paint (post b q (socket i)) (slot i) = caps b (at6 i.val) := by
  have := wide k
  by_cases z : i.val = 0
  · simp only [slot,z,paint,left,post,west,socket,Nat.zero_sub,min_eq_left (Nat.zero_le _),
      ite_true]
    cases b <;> decide +kernel
  by_cases e : i.val+1 = m k
  · have a : (socket i).val ≠ 0 := by simp only [socket]; omega
    have d : at6 i.val = 5 := by
      apply Fin.ext
      unfold m at e
      simp only [at6]
      omega
    have u : at6 ((socket i).val+1) = 4 := by
      apply Fin.ext
      have h : (socket i).val+1+1 = i.val := by simp only [socket]; omega
      have r : i.val % 6 = 5 := congrArg Fin.val d
      simp only [at6]
      omega
    rw [slot,ite_eq_right z,ite_eq_left e]
    change eastInk b (socket i) = _
    rw [eastInk,ite_eq_right a,u,d]
    cases b <;> decide +kernel
  have h : mid (socket i) = i := Fin.ext (by simp only [mid,socket]; omega)
  rw [slot,ite_eq_right z,ite_eq_right e]
  exact (post_rule b _).2.trans (by rw [h])

end
end FourColor.Augment.Local.Ladder
