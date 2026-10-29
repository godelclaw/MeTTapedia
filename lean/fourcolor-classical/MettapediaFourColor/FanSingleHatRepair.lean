import MettapediaFourColor.PairedFanReconstruction

/-!
# A single changed hat repairs the constant-leaf branch

All free ports have colour three, and both ends have colour two. Changing
one hat from zero to one breaks the forced alternation. An explicit joint
path uses zero at that hat and reverses the alternation after it. The hub
uses three. The same construction works at either end and for every
positive number of petal pairs.

The theorem retains an arbitrary whole exterior colouring. The geometric
selection of the changed hat is not assumed here.
-/

namespace FourColor.FanSingleHatRepair

open Color FanDominoRepair PairedFanReconstruction

variable {m : ℕ}

def hatColour (j i : Fin (m + 1)) : Color := if i = j then c1 else c0

def left (j : Fin (m + 1)) (i : Fin m) : Color :=
  if j.val = m then c1
  else if i.val < j.val then c1 else if i.val = j.val then c0 else c2

def right (j : Fin (m + 1)) (i : Fin m) : Color :=
  if j.val = m then (if i.val + 1 = m then c0 else c2)
  else if i.val < j.val then c2 else c1

theorem path (j : Fin (m + 1)) :
    PathColours c3 c2 c2 (fun _ : Fin m => c3) (left j) (right j) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; simp only [left]; split_ifs <;> decide
  · intro i; simp only [right]; split_ifs <;> decide
  · intro i; simp only [left]; split_ifs <;> decide
  · intro i; simp only [right]; split_ifs <;> decide
  · intro i
    simp only [left,right]
    split_ifs <;> decide
  · intro i first
    have bound := i.isLt
    simp only [left]
    split_ifs <;> first | decide | omega
  · intro i k next
    have ib := i.isLt
    have kb := k.isLt
    simp only [left,right]
    split_ifs <;> first | decide | omega
  · intro i last
    simp only [right]
    split_ifs <;> first | decide | omega

theorem left_hat (j : Fin (m + 1)) (i : Fin m) :
    left j i ≠ hatColour j i.castSucc := by
  have bound := i.isLt
  have jb := j.isLt
  simp only [left,hatColour,Fin.ext_iff,Fin.val_castSucc]
  split_ifs <;> first | decide | omega

theorem right_hat (j : Fin (m + 1)) (i : Fin m) :
    right j i ≠ hatColour j i.succ := by
  have bound := i.isLt
  have jb := j.isLt
  simp only [right,hatColour,Fin.ext_iff,Fin.val_succ]
  split_ifs <;> first | decide | omega

/-- One complete field supplies the free ports and both cap edges together. -/
def reconstruct {V : Type*} (H : SimpleGraph V)
    (a b c : V) (hat : Fin (m + 1) → V) (free : Fin m → V)
    (C : H.Coloring Color) (j : Fin (m + 1))
    (ha : C a = c2) (hb : C b = c1) (hc : C c = c2)
    (hh : ∀ i, C (hat i) = hatColour j i) (hq : ∀ i, C (free i) = c3) :
    (target H a b c hat free).Coloring Color :=
  fill_general H a b c hat free C c3 (left j) (right j)
    (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide)
    (fun i => by rw [hh]; exact left_hat j i)
    (fun i => by rw [hh]; exact right_hat j i)
    (by simpa only [ha,hc,hq] using path j)

theorem exterior {V : Type*} (H : SimpleGraph V)
    (a b c : V) (hat : Fin (m + 1) → V) (free : Fin m → V)
    (C : H.Coloring Color) (j : Fin (m + 1))
    (ha : C a = c2) (hb : C b = c1) (hc : C c = c2)
    (hh : ∀ i, C (hat i) = hatColour j i) (hq : ∀ i, C (free i) = c3) (v : V) :
    reconstruct H a b c hat free C j ha hb hc hh hq (.inl v) = C v := rfl

end FourColor.FanSingleHatRepair
