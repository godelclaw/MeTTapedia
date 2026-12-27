import MettapediaFourColor.StraightPoleInnerRun

/-!
# The five forced nonpentagons determine the entire positive rim
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

variable {m : ℕ} (big : 7 ≤ m) (deg : G.degree v = m)
    (u : Fin m → W) (inj : Function.Injective u)
    (near : ∀ i, G.Adj v (u i))
    (hot : G.degree v < (rim_fives G v).card + 6)

omit [Finite W] in
include deg big hot inj near in
theorem run_size (edge : ∀ i j : Fin m, j.val = i.val + 1 → G.Adj (u i) (u j))
    (no : ¬Fan G v)
    (w : 7 ≤ G.degree (u ⟨0,by omega⟩))
    (a : G.degree (u ⟨1,by omega⟩) = 6)
    (b : G.degree (u ⟨2,by omega⟩) = 6)
    (l : G.degree (u ⟨m-2,by omega⟩) = 6)
    (r : G.degree (u ⟨m-1,by omega⟩) = 6) : m = 7 := by
  by_contra ne
  have five := inner_run big deg u inj near hot w a b l r
  let i : Fin m := ⟨3,by omega⟩
  let j : Fin m := ⟨4,by omega⟩
  let k : Fin m := ⟨5,by omega⟩
  exact no ⟨u j,u i,u k,near j,near i,near k,(edge i j rfl).symm,edge j k rfl,
    fun eq => (by decide : (3:ℕ) ≠ 5) (congrArg Fin.val (inj eq)),
    five j (show 3 ≤ 4 by decide) (by change 4 + 2 < m; omega),
    five i (le_refl _) (by change 3 + 2 < m; omega),
    five k (show 3 ≤ 5 by decide) (by change 5 + 2 < m; omega)⟩

end
end FourColor.Augment.Local.Straight.Surround
