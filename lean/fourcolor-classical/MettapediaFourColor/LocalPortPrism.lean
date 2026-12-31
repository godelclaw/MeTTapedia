import MettapediaFourColor.LocalPortChallenge

/-!
# Requesting a change of one edge difference

One round uses any number of actual Kempe components, all at the
same nonzero difference. Reading the returning arc gives the exact
effect on every edge of a boundary of arbitrary length.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}

def gap (z : Fin n → W) (p : W → Ink) (i : Fin n) : Ink :=
  p (z i) + p (z (i+1))

abbrev Rim (H : SimpleGraph W) (z : Fin n → W) := ∀ i, H.Adj (z i) (z (i+1))

/-- At most the indicated number of rounds. -/
inductive Rounds (H : SimpleGraph W) : ℕ → (W → Ink) → (W → Ink) → Prop
  | stay {m p} : Rounds H m p p
  | step {m p q r a} : a ≠ 0 → sweep H a p q → Rounds H m q r → Rounds H (m+1) p r

theorem Rounds.route {m} (path : Rounds H m p q) : Vertex.Route H p q := by
  induction path with
  | stay => exact .refl
  | step nz move _ ih => exact (move.route nz).trans ih

theorem Rounds.mono {l m} (path : Rounds H l p q) (le : l ≤ m) : Rounds H m p q := by
  induction path generalizing m with
  | stay => exact .stay
  | step nz move _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .step nz move (ih (by omega))

theorem Rounds.trans {l m} (start : Rounds H l p q) (finish : Rounds H m q r) :
    Rounds H (m+l) p r := by
  induction start with
  | stay => exact finish.mono (by omega)
  | step nz move _ ih => exact .step nz move (ih finish)

theorem nonzero (rim : Rim H z) (ok : Vertex.Proper H p) (i) : gap z p i ≠ 0 :=
  (show ∀ x y : Ink, x ≠ y → x+y ≠ 0 by decide +kernel) _ _ (ok (rim i))

theorem turn (rim : Rim H z) (ok : Vertex.Proper H p) (nz : a ≠ 0)
    (active : gap z p i ≠ a) : Turn (p ∘ z) a i :=
  (show ∀ x y k : Ink, x ≠ y → k ≠ 0 → x+y ≠ k → bit k x ≠ bit k y
    by decide +kernel) _ _ _ (ok (rim i)) nz active

def togglePair (v : Fin n → Ink) (a : Ink) (i j l : Fin n) :=
  if l = i ∨ l = j then v l + a else v l

theorem arc_gap (ne : i ≠ j) (painted : q ∘ z = paint (p ∘ z) a (arcBit i j)) :
    gap z q = togglePair (gap z p) a i j := by
  have jumps (l) : arcBit i j l ≠ arcBit i j (l+1) ↔ l = i ∨ l = j :=
    shore_jumps ne (t := arcBit i j)
      (by intro r; unfold arcBit; split <;> simp [between] <;> omega) l
  have rule : ∀ x y k : Ink, ∀ s t : F2,
      (if s = 0 then x else x+k) + (if t = 0 then y else y+k) =
        if s ≠ t then x+y+k else x+y := by decide +kernel
  funext l
  change (q ∘ z) l + (q ∘ z) (l+1) = _
  rw [painted]
  unfold paint togglePair
  rw [rule]
  by_cases e : l = i ∨ l = j
  · rw [ite_eq_left ((jumps l).mpr e),ite_eq_left e]; rfl
  rw [ite_eq_right (mt (jumps l).mp e),ite_eq_right e]; rfl

variable [Finite W]

theorem request (disk : PlanarCuts H z) (ok : Vertex.Proper H p) (nz : a ≠ 0)
    {m} (read : PlanarCuts.Reads H p a z m) (act : Turn (p ∘ z) a i) :
    ∃ q, Rounds H 1 p q ∧ gap z q = togglePair (gap z p) a i (m i) := by
  obtain ⟨q,path,h⟩ := (disk.exact_mask ok nz read).mp (read.1.arc act)
  exact ⟨q,.step nz path .stay,arc_gap ((read.1.moved i).mpr act).symm h⟩

end
end FourColor.Augment.Local.Port.Dual.Prism
