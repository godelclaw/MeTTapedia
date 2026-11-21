import MettapediaFourColor.PairedFanReconstruction

/-!
# A closed paired path with its last hat retained

The first hats use the hub colour, while the final hat has a different
colour. The last free port differs from both. Resetting the common end
vertex to that free colour leaves a prefix with different end colours;
one final pair completes the whole joint path. No bound on width is used.
-/
namespace FourColor.ClosedFanRetainedHatPath

open Color SimpleGraph FanDominoRepair PairedFanReconstruction

noncomputable section

private theorem fourth : ∀ a b c : Color,
    ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide +kernel

theorem append {k : ℕ} (u b v d : Color) (q : Fin (k + 1) → Color)
    (left right : Fin k → Color)
    (vb : v ≠ b) (vu : v ≠ u) (du : d ≠ u) (db : d ≠ b) (vd : v ≠ d)
    (last : q (Fin.last k) = b)
    (prior : PathColours u b v (fun i => q i.castSucc) left right) :
    PathColours u b b q (Fin.snoc left v) (Fin.snoc right d) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using vu
    · simpa only [Fin.snoc_castSucc] using prior.left_hub j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using du
    · simpa only [Fin.snoc_castSucc] using prior.right_hub j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last,last] using vb
    · simpa only [Fin.snoc_castSucc] using prior.left_blocked j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last,last] using db
    · simpa only [Fin.snoc_castSucc] using prior.right_blocked j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using vd
    · simpa only [Fin.snoc_castSucc] using prior.pair j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro _
      simpa only [Fin.snoc_last] using vb.symm
    · intro first
      simpa only [Fin.snoc_castSucc] using prior.first j first
  · intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i
    · intro impossible
      have := j.isLt
      simp only [Fin.val_last] at impossible
      omega
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · intro next
        simpa only [Fin.snoc_castSucc,Fin.snoc_last] using prior.last a next
      · intro next
        simpa only [Fin.snoc_castSucc] using prior.next a b next
  · intro i lastIndex
    have same : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
    simpa only [same,Fin.snoc_last] using db

def reconstruct {k : ℕ} {W : Type*} (H : SimpleGraph W)
    (tip : W) (hats : Fin (k + 2) → W) (frees : Fin (k + 1) → W)
    (C : H.Coloring Color) (u v : Color)
    (tipHub : C tip ≠ u) (tipHat : C tip ≠ v) (hatHub : v ≠ u)
    (atHat : ∀ i : Fin (k + 1), C (hats i.castSucc) = u)
    (atLastHat : C (hats (Fin.last (k + 1))) = v)
    (atLastFree : C (frees (Fin.last k)) = C tip) :
    (target H tip tip tip hats frees).Coloring Color := by
  let possible := FanDominoRepair.reconstruct u (C tip) v
    (fun i : Fin k => C (frees i.castSucc)) tipHub (Or.inl tipHat)
  let l : Fin k → Color := Classical.choose possible
  let r : Fin k → Color := Classical.choose (Classical.choose_spec possible)
  have path := Classical.choose_spec (Classical.choose_spec possible)
  let d := Classical.choose (fourth u (C tip) v)
  have du := (Classical.choose_spec (fourth u (C tip) v)).1
  have db := (Classical.choose_spec (fourth u (C tip) v)).2.1
  have dv := (Classical.choose_spec (fourth u (C tip) v)).2.2
  let left : Fin (k + 1) → Color := Fin.snoc l v
  let right : Fin (k + 1) → Color := Fin.snoc r d
  have joint : PathColours u (C tip) (C tip) (fun i => C (frees i)) left right :=
    append u (C tip) v d _ l r tipHat.symm hatHub du db dv.symm atLastFree path
  apply fill_general H tip tip tip hats frees C u left right tipHub tipHub tipHub
  · intro i
    rw [atHat]
    exact joint.left_hub i
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have same : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
      simpa only [right,Fin.snoc_last,same,atLastHat] using dv
    · have same : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      simpa only [right,Fin.snoc_castSucc,same,atHat] using path.right_hub j
  · exact joint

theorem exterior {k : ℕ} {W : Type*} (H : SimpleGraph W)
    (tip : W) (hats : Fin (k + 2) → W) (frees : Fin (k + 1) → W)
    (C : H.Coloring Color) (u v : Color)
    (tipHub : C tip ≠ u) (tipHat : C tip ≠ v) (hatHub : v ≠ u)
    (atHat : ∀ i : Fin (k + 1), C (hats i.castSucc) = u)
    (atLastHat : C (hats (Fin.last (k + 1))) = v)
    (atLastFree : C (frees (Fin.last k)) = C tip) (w : W) :
    reconstruct H tip hats frees C u v tipHub tipHat hatHub atHat atLastHat atLastFree
      (.inl w) = C w := rfl

end
end FourColor.ClosedFanRetainedHatPath
