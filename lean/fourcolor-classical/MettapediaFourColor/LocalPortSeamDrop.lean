import MettapediaFourColor.LocalPortSeamTurn

/-!
# Where the opposite switch gains an agreement

The switch removes the starting turn. It can only create a new
turn at the second endpoint, and even there it needs a hat over an
agreement between two seams.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {n : ℕ} [NeZero n] {w : Word (2 * n)} {i j k : Fin n}

def jump (w : Word (2 * n)) (i : Fin n) := w (seam i) + w (seam (i+1))

theorem active (c : i ∈ turns w) : jump w i ≠ 0 :=
  mt (ink_zero _ _).mp (mem_turns.mp c)

theorem split (p : Proper w) (c : i ∈ turns w) :
    bit (jump w i) (w (seam i)) ≠ bit (jump w i) (w (hat i)) ∧
    bit (jump w i) (w (seam (i+1))) ≠ bit (jump w i) (w (hat i)) := by
  have x := p (seam i)
  have y := p (hat i)
  rw [(edge i).1] at x
  rw [(edge i).2] at y
  exact (show ∀ x y z : Ink, x ≠ z → x ≠ y → y ≠ z →
    bit (x+z) x ≠ bit (x+z) y ∧ bit (x+z) z ≠ bit (x+z) y
    by decide +kernel) _ _ _ (mem_turns.mp c) x y

theorem remove (p : Proper w) (c : i ∈ turns w) {h : Fin (2 * n)}
    (along : h = hat j ∨ h = seam j) (ne : i ≠ j) :
    i ∉ turns (trade w (jump w i) (hat i) h) := by
  have ⟨x,y⟩ := split p c
  rw [mem_turns,not_not]
  unfold trade
  have swaps := (show ∀ x y : Ink, x+(x+y) = y ∧ x = y+(x+y) by decide +kernel)
    (w (seam i)) (w (seam (i+1)))
  have diff := ends along ne
  by_cases a : between (hat i) h (seam i)
  · have b : ¬between (hat i) h (seam (i+1)) :=
      fun b => diff ⟨fun _ => b,fun _ => a⟩
    rw [ite_eq_left (And.intro a x), ite_eq_right (not_and_of_not_left _ b)]
    exact swaps.1
  have b : between (hat i) h (seam (i+1)) :=
    Classical.byContradiction fun b => diff (iff_of_false a b)
  rw [ite_eq_left (And.intro b y), ite_eq_right (not_and_of_not_left _ a)]
  exact swaps.2

theorem boundary {h : Fin (2 * n)} (along : h = hat j ∨ h = seam j)
    (off : i ≠ k) (away : j ≠ k) (a : Ink)
    (next : k ∈ turns (trade w a (hat i) h)) : k ∈ turns w := by
  rw [mem_turns] at next ⊢
  intro eq
  apply next
  simp only [trade,sides along off away,eq]

theorem corner {h : Fin (2 * n)} (along : h = hat j ∨ h = seam j) (a : Ink)
    (seen : bit a (w h) = bit a (w (hat i)))
    (next : j ∈ turns (trade w a (hat i) h)) (old : j ∉ turns w) :
    h = hat j ∧ bit a (w (seam j)) ≠ bit a (w (hat i)) := by
  rw [mem_turns,not_not] at old
  rw [mem_turns] at next
  have opposite : bit a (w (seam j)) ≠ bit a (w (hat i)) := by
    intro e
    apply next
    simp only [trade,← old,e,ne_eq,not_true_eq_false,and_false,ite_false]
  exact ⟨along.resolve_right (by rintro rfl; exact opposite seen),opposite⟩

theorem replace (p : Proper w) (c : i ∈ turns w) {h : Fin (2 * n)}
    (along : h = hat j ∨ h = seam j) (ne : i ≠ j)
    (same : bit (jump w i) (w h) = bit (jump w i) (w (hat i)))
    (min : (turns w).card ≤ (turns (trade w (jump w i) (hat i) h)).card) :
    h = hat j ∧ j ∉ turns w ∧
      bit (jump w i) (w (seam j)) ≠ bit (jump w i) (w (hat i)) := by
  let v := trade w (jump w i) (hat i) h
  have top : ¬ turns v ⊆ (turns w).erase i := by
    intro s
    exact (Finset.card_lt_card (Finset.erase_ssubset c)).not_ge
      (min.trans (Finset.card_le_card s))
  obtain ⟨k,next,old⟩ := Finset.not_subset.mp top
  have off : i ≠ k := by
    rintro rfl
    exact remove p c along ne next
  have prev : k ∉ turns w := fun m => old (Finset.mem_erase.mpr ⟨off.symm,m⟩)
  have : j = k := Classical.byContradiction fun a => prev (boundary along off a _ next)
  subst k
  have ⟨x,y⟩ := corner along _ same next prev
  exact ⟨x,prev,y⟩

end
end FourColor.Augment.Local.Port.Dual.RingWalk
