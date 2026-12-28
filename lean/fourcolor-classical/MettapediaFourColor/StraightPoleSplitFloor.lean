import MettapediaFourColor.StraightPoleTwoEnds
import MettapediaFourColor.StraightPoleWindowsField
import MettapediaFourColor.StraightPoleHotFit

/-!
# The only cheap seven with several large neighbours contains the split fan
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

open Port.Wheel Parallel.Ternary.Window Fin.NatCast
variable {n : ℕ}

def quota (m : ℕ) :=
  if m ≤ 1 then 37 else if m = 2 then 43 else if m = 3 then 48 else
    if m = 4 then 54 else 60

def splitAt (f : Index 2 → ℕ) (i : Index 2) :=
  f (i+1) = 5 ∧ f (i+2) = 5 ∧ f (i+3) = 6 ∧ f (i+4) = 5 ∧ f (i+5) = 5

instance (f : Index 2 → ℕ) (i : Index 2) : Decidable (splitAt f i) := by
  unfold splitAt
  infer_instance

set_option maxRecDepth 8192 in
theorem split_check : ∀ a b c d e f : Fin 3,
    let g : Index 2 → ℕ := ![7,a.val+5,b.val+5,c.val+5,d.val+5,e.val+5,f.val+5]
    2 ≤ peaks g → floorSum g < quota (peaks g) → splitAt g 0 ∨ splitAt g 1 := by
  decide +kernel

theorem split_floor (f : Index 2 → ℕ) (lo : ∀ i, 5 ≤ f i) (first : 7 ≤ f 0)
    (many : 2 ≤ peaks f) (cheap : floorSum f < quota (peaks f)) :
    splitAt f 0 ∨ splitAt f 1 := by
  let g (i) := min 7 (f i)
  let c (i) : Fin 3 := ⟨g i - 5,by unfold g; omega⟩
  have shape : ![7,(c 1).val+5,(c 2).val+5,(c 3).val+5,(c 4).val+5,
      (c 5).val+5,(c 6).val+5] = g := by
    have read (i) : (c i).val+5 = g i := Nat.sub_add_cancel (le_min (by decide) (lo _))
    simp only [read]
    funext i
    fin_cases i <;> first | rfl | exact (min_eq_left first).symm
  have test := split_check (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
  dsimp only at test
  rw [shape] at test
  have eq : peaks g = peaks f := by
    simp only [peaks,elevated,g,show ∀ x : ℕ, 7 ≤ min 7 x ↔ 7 ≤ x by omega]
  rw [eq] at test
  have pass := test many (by simpa only [floorSum,g,floor_cap] using cheap)
  simpa only [splitAt,g,show ∀ x : ℕ, min 7 x = 5 ↔ x = 5 by omega,
    show ∀ x : ℕ, min 7 x = 6 ↔ x = 6 by omega] using pass

include geo in
theorem rotate_window (d : G.Dart) (hub : G.degree d.fst = n + 5)
    (f : Index n → ℕ) (win : Works f) (j : Index n)
    (h : Matches f (fun i => G.degree (petal R d (-(j+i))))) : HasWindow R := by
  let e := WheelNeighborhood.around R d (-j).val
  have first : e.fst = d.fst := WheelNeighborhood.around_fst R d _
  refine ⟨n,e,f,by rwa [first],win,?_⟩
  intro i
  dsimp only [e]
  rw [petal_turn geo d hub (-j) (-i),show -j + -i = -(j+i) by abel]
  exact h i

include geo in
theorem split_window (d : G.Dart) (hub : G.degree d.fst = 7) (i : Index 2)
    (hit : splitAt (fun j => G.degree (petal R d (-j))) i) : HasWindow R := by
  apply rotate_window geo d hub splitFan splitFan_works i
  obtain ⟨a,b,c,h,e⟩ := hit
  intro j
  fin_cases j
  · exact .inl rfl
  · exact .inr a
  · exact .inr b
  · exact .inr c
  · exact .inr h
  · exact .inr e
  exact .inl rfl

end
end FourColor.Augment.Local.Straight.Surround
