import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeSeparator

/-!
# Individual simultaneous flips compare entries within a disagreement class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

abbrev Site (I : Type*) := Vec I × Vec I

def color (z : Site I) := diff z.1 z.2
def move (i : I) (z : Site I) := (flip i z.1,flip i z.2)

structure Schedule (I J : Type*) where
  start : J → Site I
  dir : J → I

variable {J : Type*} [Fintype I] [Fintype J] {w : Table I} {R : Schedule I J}

def Schedule.finish (R : Schedule I J) (e : J) := move (R.dir e) (R.start e)

omit [Fintype I] [Fintype J] in
theorem Schedule.internal (R : Schedule I J) : Internal R.start R.finish color :=
  fun _ => (same _ _ _).symm

def gradients (R : Schedule I J) : Table I →ₗ[ℝ] (J → ℝ) where
  toFun w := gradient R.start R.finish (Function.uncurry w)
  map_add' _ _ := by ext; simp [gradient,Function.uncurry]; ring
  map_smul' _ _ := by ext; simp [gradient,Function.uncurry]; ring

omit [Fintype I] [Fintype J] in
theorem gradients_zero (R : Schedule I J) (h : Fair w) : gradients R w = 0 := by
  ext j
  exact sub_eq_zero.mpr ((fair_iff.mp h) _ _ _)

omit [Fintype J] in
theorem complete (h : Detects (gradients R)) : Connects R.start R.finish color := by
  intro f hf x y he
  let w := Function.curry f
  have hw : gradients R w = 0 := funext fun j => sub_eq_zero.mpr (hf j)
  have heq : w = balance w :=
    detects_iff.mp h (Prod.ext (hw.trans (gradients_zero R (is_fair w)).symm) (preserves w).symm)
  change w x.1 x.2 = w y.1 y.2
  rw [heq]
  exact congrArg (fun d => weight w d / size I) he

theorem independent (h : Detects (gradients R)) (hn : Fintype.card J = Fintype.card (Window I) * 2) :
    Function.Surjective (gradient R.start R.finish) := by
  have he : Module.finrank ℝ (Table I) =
      Module.finrank ℝ ((J → ℝ) × (Vec I → ℝ)) := by
    rw [dimension,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,hn,square]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp (detects_iff.mp h)
  intro v
  obtain ⟨w,hw⟩ := hs (v,0)
  exact ⟨Function.uncurry w,congrArg Prod.fst hw⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
