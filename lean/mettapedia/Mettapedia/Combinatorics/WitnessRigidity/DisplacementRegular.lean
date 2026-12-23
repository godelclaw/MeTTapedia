import Mettapedia.Combinatorics.WitnessRigidity.DisplacementCost

/-!
# The comparison uses regular maps with no common invisible direction
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Displacement
open Finset

open Orbit

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {f : X → Y} {H : X → X → Y}

theorem regular_of_polar (p : Polar f H) (i : Function.Injective (fun x => f x - f (-x))) :
    Regular f H := by
  have t (x y : X) : H x y = H y x := by
    have e := congrArg f (add_comm x y)
    rw [p.1,p.1,add_comm (f x),add_right_inj] at e
    exact e
  refine ⟨p.1,?_,t,i⟩
  intro x y z
  rw [t x,p.2,t y,t z]

variable {K : Type*} [Field K]

theorem faithful :
    Function.Injective (augmented (K := K) (interaction (K := K))) := by
  intro x y e
  apply Prod.ext
  · have t := congrArg (fun a => a.2.2) (congrFun e (0,1))
    simpa [augmented] using t
  have t := congrArg (fun a => a.2.2.1) (congrFun e ((1,0,0),0))
  simpa [augmented] using t

theorem bent_odd (two : (2 : K) ≠ 0) :
    Function.Injective (fun x : Space K × K => reveal K bent x - reveal K bent (-x)) := by
  intro x y e
  have i : ∀ a b : K, 2*a = 2*b → a = b := fun _ _ => mul_left_cancel₀ two
  have p := congrArg (fun a => a.1.1) e
  have q := congrArg (fun a => a.1.2.1) e
  have r := congrArg (fun a => a.1.2.2) e
  have s := congrArg (fun a => a.2.1) e
  simp only [reveal,bent,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg] at p q r s
  exact Prod.ext (Prod.ext (i _ _ (by linear_combination p))
    (Prod.ext (i _ _ (by linear_combination q)) (i _ _ (by linear_combination r))))
      (i _ _ (by linear_combination s))

theorem straight_odd (two : (2 : K) ≠ 0) :
    Function.Injective (fun x : Space K × K => reveal K straight x - reveal K straight (-x)) := by
  intro x y e
  have i : ∀ a b : K, 2*a = 2*b → a = b := fun _ _ => mul_left_cancel₀ two
  have p := congrArg (fun a => a.1.1) e
  have q := congrArg (fun a => a.1.2.1) e
  have r := congrArg (fun a => a.1.2.2) e
  have s := congrArg (fun a => a.2.1) e
  simp only [reveal,straight,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg] at p q r s
  exact Prod.ext (Prod.ext (i _ _ (by linear_combination q))
    (Prod.ext (i _ _ (by linear_combination p)) (i _ _ (by linear_combination r))))
      (i _ _ (by linear_combination s))

theorem regular (two : (2 : K) ≠ 0) :
    Regular (reveal K (bent (K := K))) (augmented interaction) ∧
    Regular (reveal K (straight (K := K))) (augmented interaction) :=
  ⟨regular_of_polar shared_polar.1 (bent_odd two),
    regular_of_polar shared_polar.2 (straight_odd two)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Displacement
