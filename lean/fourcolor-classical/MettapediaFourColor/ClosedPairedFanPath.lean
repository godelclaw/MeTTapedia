import MettapediaFourColor.PairedFanReconstruction

/-!
# Reconstruction of a closed paired fan after one internal hat changes

Both ends of the petal path meet the same retained vertex. With every
free port coloured one, changing the second hat from zero to three gives
one explicit colouring at every width at least two. The hub uses one;
every exterior value is retained from the same complete field.
-/
namespace FourColor.ClosedPairedFanPath

open Color SimpleGraph FanDominoRepair PairedFanReconstruction

variable {m : ℕ}

def hatValue (i : Fin (m + 1)) : Color := if i.val = 1 then c3 else c0
def left (i : Fin m) : Color := if i.val = 0 then c3 else if i.val = 1 then c0 else c2
def right (i : Fin m) : Color := if i.val = 0 then c2 else c3

theorem path (many : 2 ≤ m) :
    PathColours c1 c2 c2 (fun _ : Fin m => c1) left right := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; simp only [left]; split_ifs <;> decide
  · intro i; simp only [right]; split_ifs <;> decide
  · intro i; simp only [left]; split_ifs <;> decide
  · intro i; simp only [right]; split_ifs <;> decide
  · intro i; simp only [left,right]; split_ifs <;> decide
  · intro i first; simp [left,first]
  · intro i j next
    simp only [left,right]
    split_ifs <;> first | decide | omega
  · intro i last
    simp only [right]
    split_ifs <;> first | decide | omega

theorem left_hat (i : Fin m) : left i ≠ hatValue i.castSucc := by
  simp only [left,hatValue,Fin.val_castSucc]
  split_ifs <;> first | decide | omega

theorem right_hat (i : Fin m) : right i ≠ hatValue i.succ := by
  simp only [right,hatValue,Fin.val_succ]
  split_ifs <;> first | decide | omega

def reconstruct {W : Type*} (many : 2 ≤ m) (H : SimpleGraph W)
    (tip : W) (hats : Fin (m + 1) → W) (frees : Fin m → W)
    (C : H.Coloring Color) (atTip : C tip = c2)
    (atHat : ∀ i, C (hats i) = hatValue i) (atFree : ∀ i, C (frees i) = c1) :
    (target H tip tip tip hats frees).Coloring Color :=
  fill_general H tip tip tip hats frees C c1 left right
    (by rw [atTip]; decide) (by rw [atTip]; decide) (by rw [atTip]; decide)
    (fun i => by rw [atHat]; exact left_hat i)
    (fun i => by rw [atHat]; exact right_hat i)
    (by simpa only [atTip,atFree] using path many)

theorem exterior {W : Type*} (many : 2 ≤ m) (H : SimpleGraph W)
    (tip : W) (hats : Fin (m + 1) → W) (frees : Fin m → W)
    (C : H.Coloring Color) (atTip : C tip = c2)
    (atHat : ∀ i, C (hats i) = hatValue i) (atFree : ∀ i, C (frees i) = c1) (v : W) :
    reconstruct many H tip hats frees C atTip atHat atFree (.inl v) = C v := rfl

end FourColor.ClosedPairedFanPath
