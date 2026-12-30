import MettapediaFourColor.LocalPortBinaryDistance

/-!
# When a colour must repeat after a shift
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

def Shift (s a b : Ink) := a = b ∨ a + s = b

variable {s a b c d x y z u v w : Ink}

/-- A triangle uses the three colours other than d. The two
opposite tips, initially a, see b and c. If a shift in direction s
separates the tips, a must be paired with the fourth colour. -/
theorem Shift.tips (hs : s ≠ 0) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (ax : Shift s a x) (ay : Shift s a y) (bu : Shift s b u) (cv : Shift s c v)
    (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) :
    x = y ∨ a + s = d := by
  have one : a + s = b ∨ a + s = c ∨ a + s = d :=
    (show ∀ i j k l t : Ink, t ≠ 0 → i ≠ j → i ≠ k → j ≠ k →
        i ≠ l → j ≠ l → k ≠ l → i+t = j ∨ i+t = k ∨ i+t = l by decide +kernel)
      _ _ _ _ _ hs ab ac bc ad bd cd
  have eq {f r : Ink} (h : a + s = f) (ok : Shift s f r) (xr : x ≠ r) (yr : y ≠ r) :
      x = y := by
    subst f
    exact (show ∀ a s x y r : Ink, Shift s a x → Shift s a y →
        (a+s = r ∨ a+s+s = r) → x ≠ r → y ≠ r → x = y by
      unfold Shift
      decide +kernel) _ _ _ _ _ ax ay ok xr yr
  exact one.elim (fun h => .inl (eq h bu xu yu))
    fun h => h.imp_left fun e => eq e cv xv yv

/-- Two copies still seeing the same pole cannot split if they
are paired with that pole. -/
theorem Shift.pole (ax : Shift s a x) (ay : Shift s a y) (dw : Shift s d w)
    (xw : x ≠ w) (yw : y ≠ w) (step : x = y ∨ a + s = d) : x = y := by
  rcases step with r|r
  · exact r
  subst d
  exact (show ∀ a s x y w : Ink, Shift s a x → Shift s a y →
      Shift s (a+s) w → x ≠ w → y ≠ w → x = y by
    unfold Shift
    decide +kernel) _ _ _ _ _ ax ay dw xw yw

theorem relay (i : x = y ∨ a + s = d) (j : y = z ∨ a + s = d) :
    x = z ∨ a + s = d :=
  i.elim (fun h => j.imp_left h.trans) Or.inr

end
end FourColor.Augment.Local.Port.Vertex.Loom
