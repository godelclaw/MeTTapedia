import MettapediaFourColor.LocalLadderPeak

/-! # Complete the optimal cut without changing signs

Cross every tie. At a post pick its middle slot, except that the first
post picks slot zero. This leaves slots one and last on each rail.
The far fold pairs the last slots. At the near fold replace three
rungs by four verticals, absorbing both slots numbered one. -/
namespace FourColor.Augment.Local.Ladder.Best
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def chosenSlot (x : X k) := if x.val = 0 then first k else mid x

def partner : V k → V k
  | .inr (.inr (b,q,y)) => tie b (!q) y
  | .inr (.inl (b,q,x)) => foot b q (chosenSlot x)
  | .inl (t,j) =>
    let b := northOrSouth t
    let d := (index b t).val
    let i := (foldAt (localAt b j)).val
    let horizontal := bar t (mate t j)
    if d = 0 then
      if i = 1 then line b (one k) j
      else if i+1 = m k then horizontal
      else cap b j
    else if d = 1 then
      if i = 1 then bar (endAt k b) j
      else if i = 0 then line b (two k) j
      else horizontal
    else if d = 2 ∧ i = 0 then line b (one k) j
    else horizontal

theorem at_foot (b q : Bool) (i : J k) :
    partner (foot b q i) =
      if i.val = 1 then line b (one k) (col b q i)
      else if i.val + 1 = m k then bar (endAt k b) (mate 0 (col b q i))
      else post b q (socket i) := by
  have d : index b (endAt k b) = endAt k false := by
    rw [← index_end b,index_index]
  have e : (endAt k b).val % 2 = 0 % 2 := by cases b <;> simp [endAt,h]
  simp only [foot,bar,partner,end_side,d,local_col,place,cap_col,mates e]
  rfl

theorem at_one (b q : Bool) (i : J k) :
    partner (line b (one k) (col b q i)) =
      if i.val = 1 then foot b q i
      else if i.val = 0 then line b (two k) (col b q i)
      else line b (one k) (mate 1 (col b q i)) := by
  simp only [line,bar,partner,side b (one k) (Nat.le_succ 1),index_index,local_col,
    place,mates (index_parity b (one k))]
  rfl

theorem at_two (b q : Bool) (i : J k) :
    partner (line b (two k) (col b q i)) =
      if i.val = 0 then line b (one k) (col b q i)
      else line b (two k) (mate 2 (col b q i)) := by
  simp only [line,bar,partner,side b (two k) le_rfl,index_index,local_col,
    place,mates (index_parity b (two k))]
  simp [two,one]

theorem plug {i : J k} (a : i.val ≠ 1) (e : i.val + 1 ≠ m k) :
    chosenSlot (socket i) = i := by
  apply Fin.ext
  have := wide k
  unfold chosenSlot
  split_ifs <;> simp only [socket,mid,first] at * <;> omega

theorem post_pair (b q : Bool) (x : X k) :
    (graph k).Adj (post b q x) (partner (post b q x)) ∧
    partner (partner (post b q x)) = post b q x := by
  have w := wide k
  have a : (chosenSlot x).val ≠ 1 := by unfold chosenSlot; split <;> simp only [first,mid] <;> omega
  have f : (chosenSlot x).val + 1 ≠ m k := by
    unfold chosenSlot; split <;> simp only [first,mid] <;> omega
  have s : socket (chosenSlot x) = x := by
    unfold chosenSlot
    split
    · apply Fin.ext; simp only [socket,first]; omega
    exact socket_mid x
  have d : (graph k).Adj (post b q (socket (chosenSlot x))) (foot b q (chosenSlot x)) :=
    ⟨_,attach _ _ _⟩
  rw [s] at d
  exact ⟨d,by change partner (foot _ _ _) = _; rw [at_foot,ite_eq_right a,ite_eq_right f,s]⟩

theorem fold_last (b q : Bool) (i : J k) (e : i.val + 1 = m k) :
    mate 0 (col b q i) = col b (!q) i := by
  have p := even k
  have w := wide k
  have d : mate 0 (ray q i) = ray (!q) i := by
    apply Fin.ext
    cases q <;> simp only [mate,east,ray,next,prev,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false] <;>
      split_ifs <;> simp only <;> omega
  cases b <;> simp [col,localAt,mate_flip,d]

theorem fold_first (b q : Bool) (i : J k) (e : i.val = 0) :
    mate 2 (col b q i) = col b (!q) i := by
  have w := wide k
  have d : mate 2 (ray q i) = ray (!q) i := by
    apply Fin.ext
    cases q <;> simp only [mate,east,ray,next,prev,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false] <;>
      split_ifs <;> simp only <;> omega
  cases b <;> simp [col,localAt,mate_flip,d]

theorem foot_return (b q : Bool) (i : J k) :
    partner (partner (foot b q i)) = foot b q i := by
  rw [at_foot]
  split
  · rw [at_one,ite_eq_left (by assumption)]
  next a =>
    split
    next f =>
      rw [fold_last b q i f]
      change partner (foot b (!q) i) = _
      rw [at_foot,ite_eq_right a,ite_eq_left f,fold_last b (!q) i f,Bool.not_not]
      rfl
    next f =>
      change foot b q (chosenSlot (socket i)) = _
      rw [plug a f]

end
end FourColor.Augment.Local.Ladder.Best
