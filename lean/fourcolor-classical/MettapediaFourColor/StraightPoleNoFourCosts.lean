import MettapediaFourColor.StraightPoleExactRim

/-!
# Four consecutive savings of eight or more overspend the rim
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}


theorem AroundCost.outer {p a b : ℕ} (h : AroundCost p a b)
    (low : p < 8) (big : 8 ≤ a) : 9 ≤ a ∧ 10 ≤ p+a := by
  obtain ⟨_,_,u,v⟩ := h
  have := mt (fun i => (u i).1) low.not_ge
  have := fun i => (v i).1
  omega

theorem AroundCost.inner {b a p : ℕ} (h : AroundCost b a p)
    (low : p < 8) (big : 8 ≤ a) : 9 ≤ a ∧ 10 ≤ a+p := by
  have r : AroundCost p a b :=
    ⟨h.1,fun i => (h.2.1 i).symm,fun i => (h.2.2.1 i).symm,
      fun i => ⟨(h.2.2.2 i).2.1,(h.2.2.2 i).1,(h.2.2.2 i).2.2.symm⟩⟩
  rw [add_comm]
  exact r.outer low big

theorem four_costs {p a b c d x y z : ℕ}
    (l : AroundCost p a b) (r : AroundCost c d x) (t : AroundCost x y z)
    (u : p+a+b+c+d+x+y ≤ 40) (v : a+b+c+d+x+y+z ≤ 40)
    (ha : 8 ≤ a) (hb : 8 ≤ b) (hc : 8 ≤ c) (hd : 8 ≤ d) : False := by
  have total : 32 < a+b+c+d := by
    by_contra! h
    have := (l.2.2.1 (by omega)).1
    have := (r.2.2.1 (by omega)).2
    omega
  have left := (l.outer (by omega) ha).2
  have right := (r.inner (by omega) hd).2
  have pos : y ≠ 0 := fun hy => by have := t.2.1 hy; omega
  have := t.1
  omega

variable {f : Index n → ℕ}

theorem ExactRim.not_four (h : ExactRim f) (i : Index n)
    (a : 8 ≤ f i) (b : 8 ≤ f (i+1)) (c : 8 ≤ f (i+1+1))
    (d : 8 ≤ f (i+1+1+1)) : False := by
  have u := h.seven (i-1)
  have l := h.arc (i-1)
  rw [sub_add_cancel] at u l
  exact four_costs l (h.arc (i+1+1)) (h.arc (i+1+1+1+1)) u (h.seven i) a b c d

end
end FourColor.Augment.Local.Straight.Surround
