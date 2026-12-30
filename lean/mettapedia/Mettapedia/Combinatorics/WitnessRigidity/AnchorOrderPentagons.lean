import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPaired

/-!
# The two complementary pentagons and their paired diagonal
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open SpokeFit PatternRate
namespace Pentagon

abbrev Point := Fin 5
abbrev Letter := Bool × Point

def step (h : Bool) : Point := if h then 2 else 1

def next (x : Letter) : Letter := (x.1,x.2 + step x.1)

def adj (h : Bool) (x y : Point) : Bool :=
  x == y || x + step h == y || y + step h == x

theorem symmetry : ∀ i p q, adj i p q = true → adj i q p = true := by
  decide +kernel

theorem complement : ∀ (i : Bool) (p q : Point), p ≠ q →
    (adj i p q = true ↔ ¬adj (!i) p q = true) := by
  decide +kernel

def layout : Layout Bool Point where
  good i p q := adj i p q = true
  refl := by intro i p; simp [adj]
  sym := symmetry
  swap i _ _ := i = true
  sym_swap := fun _ _ _ h => h
  key := ⟨fun z => z.1.val*5+z.2.val,by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change a.val*5+b.val = c.val*5+d.val at h
    exact Prod.ext (show a = c from Fin.ext (by omega)) (show b = d from Fin.ext (by omega))⟩

abbrev T := 600
def A : ℝ := 2*(T:ℝ)^3
def small := layout.frame.price A 1
def large := layout.frame.price A A

theorem normal_small : Normal small := layout.frame.norm A 1
theorem normal_large : Normal large := layout.frame.norm A A

theorem edge_signs (x y : Letter) : SameSign (small x y) (large x y) :=
  layout.frame.single (by norm_num [A,T]) x y

theorem cycle_signs (C : Cycle (full Letter)) :
    SameSign (C.weight small) (C.weight large) :=
  layout.frame.signs C (by norm_num [A,T])

theorem diagonal (h : Bool) {i j : Point} (hn : i ≠ j) (d : ℝ) :
    layout.frame.price A d (h,i) (h,j) + layout.frame.price A d (!h,i) (!h,j) = 2-d :=
  layout.paired hn (complement h i j hn) (by cases h <;> simp [layout]) A d

theorem small_code : 5 ≤ alpha (full Letter) small 2 := by
  have he := layout.code (D := univ) (i := false) (j := true)
    (fun p _ q _ h => complement false p q h) (by simp [layout]) A
  simpa [Point,Letter,small] using he

theorem walk (d : ℝ) :
    let c := layout.frame.price A d
    c (false,0) (false,1) + c (false,1) (false,0) +
      (c (false,0) (false,2) + c (false,2) (false,0)) = 4-2*d := by
  dsimp only
  rw [Frame.round_trip _ (by rfl),Frame.round_trip _ (by rfl)]
  have he : layout.frame.good (false,0) (false,1) := ⟨rfl,by change adj false 0 1 = true;decide⟩
  have hn : ¬ layout.frame.good (false,0) (false,2) := fun h =>
    (show ¬adj false 0 2 = true by decide) h.2
  simp only [Frame.base,ite_eq_right (show ((false,0) : Letter) ≠ (false,1) by decide),
    ite_eq_right (show ((false,0) : Letter) ≠ (false,2) by decide),ite_eq_left he,ite_eq_right hn]
  ring

end Pentagon
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
