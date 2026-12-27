import MettapediaFourColor.LocalPortParallelSwap

/-!
# Swapping a pair of labels on all sites of a boundary interval
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

def pass (l : List (Fin k)) (a b : Ink) (m : ℕ) :=
  l.foldr (fun r u => swapAt r a b u) m

def gap (i j : Fin k) := (List.finRange k).filter (fun x => decide (Dual.between i j x))

def adjust (w : Word k) (i j : Fin k) (f : Ink → Ink) : Word k :=
  fun x => if Dual.between i j x then f (w x) else w x

theorem zero_off (i j : Fin k) : ¬ Dual.between i j 0 := by simp [Dual.between]
theorem zero_unchanged (w : Word k) (i j : Fin k) (f : Ink → Ink) :
    adjust w i j f 0 = w 0 := by simp [adjust,zero_off]

theorem read_pass (w : Word k) (hw : w 0 = 0)
    {a b : Ink} (ab : code a < code b) (m : ℕ)
    (l : List (Fin k)) (h : l.Nodup) (off : 0 ∉ l) :
    Read (pass l a b m) w ↔
      Read m (fun r => if r ∈ l then tau a b (w r) else w r) := by
  induction l generalizing w with
  | nil => simp [pass]
  | cons i l ih =>
    have ni := (List.nodup_cons.mp h).1
    have d : 0 ≠ i := fun e => off (List.mem_cons.mpr (.inl e))
    change Read (swapAt i a b (pass l a b m)) w ↔ _
    rw [read_swap w hw (Ne.symm d) ab,ih _ _ (List.nodup_cons.mp h).2
      (fun h => off (List.mem_cons.mpr (.inr h)))]
    · apply iff_of_eq
      apply congrArg (Read m)
      funext r
      by_cases e : r = i
      · simp [e,ni]
      simp [e,Function.update_of_ne]
    rw [Function.update_of_ne d,hw]

theorem read_gap (w : Word k) (hw : w 0 = 0)
    (i j : Fin k) {a b : Ink} (ab : code a < code b) (m : ℕ) :
    Read (pass (gap i j) a b m) w ↔ Read m (adjust w i j (tau a b)) := by
  rw [read_pass w hw ab]
  · simp [gap]
    rfl
  · exact (List.nodup_finRange k).filter _
  simp [gap,Dual.between]

omit [NeZero k] in
theorem nested (w : Word k) (i j : Fin k) (f g : Ink → Ink) :
    adjust (adjust w i j f) i j g = adjust w i j (g ∘ f) := by
  funext r
  by_cases e : Dual.between i j r <;> simp [adjust,e]

end
end FourColor.Augment.Local.Port.Wheel.Parallel
