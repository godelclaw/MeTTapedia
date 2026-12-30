import MettapediaFourColor.HexTurnTriple

/-!
# Reading the one-pentagon exterior cut in the native chart
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

def oneDisk : Plate where
  n := 1
  k := 5
  long := by decide
  row := ![[1,5,4,3,2]]
  positive := by decide +kernel

theorem oneBoundary : oneDisk.Boundary := by constructor <;> decide +kernel

theorem oneJoined : oneDisk.Joined := by
  intro i j
  change Fin 1 at i j
  fin_cases i
  fin_cases j
  exact .refl

def capFive (x : V) (z : Fin 5 → V) : oneDisk.Label → V := ![x,z 0,z 1,z 2,z 3,z 4]

theorem cap_support (x : V) (z : Fin 5 → V) : oneDisk.support (capFive x z) = (· = x) := by
  ext u
  constructor
  · rintro ⟨i,rfl⟩
    change Fin 1 at i
    fin_cases i
    rfl
  rintro rfl
  exact ⟨(0 : Fin 1),rfl⟩

theorem cap_rim (x : V) (z : Fin 5 → V) :
    capFive x z ∘ oneDisk.rim = z := by
  funext i
  fin_cases i <;> rfl

variable [G.LocallyFinite]

theorem cap_chart (o : RimAt R x z) : oneDisk.Chart R (capFive x z) := by
  have d : G.degree x = 5 := by
    let a : Fin 5 → G.neighborSet x := fun i => ⟨z i,o.spoke i⟩
    have bij : Function.Bijective a := by
      refine ⟨fun _ _ h => o.dist (congrArg Subtype.val h),?_⟩
      intro y
      obtain ⟨i,e⟩ := o.covers y.property
      exact ⟨i,Subtype.ext e⟩
    rw [← G.card_neighborSet_eq_degree x,← Fintype.card_congr (Equiv.ofBijective a bij)]
    exact Fintype.card_fin 5
  constructor
  · intro i
    change Fin 1 at i
    fin_cases i
    exact d
  intro i j
  change Fin 1 at i
  fin_cases i
  change Fin 5 at j
  fin_cases j
  exacts [o.order 4,o.order 3,o.order 2,o.order 1,o.order 0]

omit [G.LocallyFinite] in
theorem cap_read (x : V) (z : Fin 5 → V)
    (cut : Divides (oneDisk.chartGraph G (capFive x z)) (capFive x z ∘ oneDisk.rim)) :
    Divides (removeSites G (· = x)) z := by
  rw [cap_rim] at cut
  change Divides (removeSites G (oneDisk.support (capFive x z))) z at cut
  rw [cap_support] at cut
  exact cut

end
end FourColor.HexTurn
