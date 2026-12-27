import Mettapedia.Combinatorics.WitnessRigidity.ComparisonLocal

/-!
# One-party indicators recover the owner of the whole value
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Finset
open scoped Classical

variable {X Y I : Type*}

noncomputable section

variable {C V : Type*}

def indicators (c : X → Y → V → C) : Map X Y (V × C) :=
  fun x y i => decide (c x y i.1 = i.2)

theorem oneParty_of_indicators {f : X → Y → C}
    (h : ∀ c, oneParty (fun x y => decide (f x y = c))) : oneParty f := by
  by_cases a : ∀ x y w, f x y = f x w
  · exact ⟨true,a⟩
  push Not at a
  obtain ⟨x,y,w,ne⟩ := a
  have base (z) : f z y = f x y := by
    have e := (h (f x y)).balance x z y w
    have u := same_bit _ _ _ _ e (by simp [Ne.symm ne])
    simpa using u
  have row (z) (u) : f z u = f x u := by
    have e := (h (f x u)).balance x z y u
    rw [base z] at e
    have eq := bit_inj (show bit (decide (f z u = f x u)) = bit (decide (f x u = f x u))
      by omega)
    simpa using eq
  exact ⟨false,fun u t z => (row t u).trans (row z u).symm⟩

theorem indicators_iff {c : X → Y → V → C} :
    localBits (indicators c) ↔ ∀ v, oneParty (fun x y => c x y v) := by
  refine ⟨fun h v => oneParty_of_indicators (fun a => h (v,a)),?_⟩
  rintro h ⟨v,a⟩
  exact (h v).map (fun b => decide (b = a))

theorem recover {f g : V → C}
    (h : (fun i : V × C => decide (f i.1 = i.2)) =
      (fun i => decide (g i.1 = i.2))) : f = g := by
  funext v
  have t := congrFun h (v,g v)
  simpa using t

theorem colour_test [Fintype X] {c : X → Y → V → C}
    (hx : ∀ x, Function.Injective (c x)) (hy : ∀ y, Function.Injective (fun x => c x y)) :
    passes (indicators c) ↔ ∀ v, oneParty (fun x y => c x y v) := by
  have sep : separate (indicators c) :=
    ⟨fun x _ _ e => hx x (recover e),fun y _ _ e => hy y (recover e)⟩
  rw [← three,sep.iff_local,indicators_iff]

end

end Mettapedia.Combinatorics.WitnessRigidity.Comparison
