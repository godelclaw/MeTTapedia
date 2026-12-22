import MettapediaFourColor.LocalSingle

/-!
# Boundary words on two sets of rails

A meeting is two cubic vertices joined by an edge. Each rail goes in
at one vertex and out at the other. The colours on distinct inputs
follow their rails. Equal inputs must change together to a different
colour. In particular there is always a choice and never a choice of
two independent colours.
-/

namespace FourColor.Augment.Local.Rails
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

abbrev Dye := Fin 3
abbrev Port (I : Type) := Bool × I
abbrev Word (I : Type) := Port I → Dye
abbrev Event (I : Type) := I × I
variable {I : Type} {s t : Event I} {w u v : Word I}

def left (s : Event I) : Port I := (true,s.1)
def right (s : Event I) : Port I := (false,s.2)

def shade (a : Dye) : Ink := if a = 0 then (0,1) else if a = 1 then (1,0) else (1,1)

theorem shade_ne (a : Dye) : shade a ≠ 0 := (by decide +kernel : ∀ a, shade a ≠ 0) a

theorem shade_inj : Function.Injective shade := by
  intro a b
  exact (by decide +kernel : ∀ a b, shade a = shade b → a = b) a b

theorem dye_exists (a : Ink) (h : a ≠ 0) : ∃ t, shade t = a :=
  (by decide +kernel : ∀ a : Ink, a ≠ 0 → ∃ t, shade t = a) a h

def valid (a b c d : Dye) :=
  (a ≠ b ∧ c = a ∧ d = b) ∨ (a = b ∧ c = d ∧ a ≠ c)

def triple (a b c : Dye) := a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem junction (a b c d : Dye) :
    valid a b c d ↔ ∃ z, triple a d z ∧ triple b c z := by
  exact (by unfold valid triple; decide +kernel :
    ∀ a b c d, valid a b c d ↔ ∃ z, triple a d z ∧ triple b c z) a b c d

structure Join (s : Event I) (w u : Word I) : Prop where
  remote : ∀ i, i ≠ left s → i ≠ right s → u i = w i
  pair : valid (w (left s)) (w (right s)) (u (left s)) (u (right s))

theorem Join.rev (h : Join s w u) : Join s u w :=
  ⟨fun i a b => (h.remote i a b).symm,
    (by unfold valid; decide +kernel : ∀ a b c d, valid a b c d → valid c d a b) _ _ _ _ h.pair⟩

def paint (s : Event I) (w : Word I) (c : Dye) : Word I :=
  fun i => if i = left s ∨ i = right s then c else w i

@[simp] theorem paint_l (s : Event I) (w : Word I) (c : Dye) : paint s w c (left s) = c :=
  ite_eq_left (.inl rfl)
@[simp] theorem paint_r (s : Event I) (w : Word I) (c : Dye) : paint s w c (right s) = c :=
  ite_eq_left (.inr rfl)

theorem paint_paint (s : Event I) (w : Word I) (c d : Dye) :
    paint s (paint s w c) d = paint s w d := by
  funext i
  simp only [paint]
  split <;> rfl

theorem paint_same (h : w (left s) = w (right s)) : paint s w (w (left s)) = w := by
  funext i
  unfold paint
  split
  next r => rcases r with rfl|rfl <;> simp [h]
  rfl

theorem paint_join {c : Dye} (h : w (left s) = w (right s)) (n : w (left s) ≠ c) :
    Join s w (paint s w c) :=
  ⟨fun _ a b => ite_eq_right (not_or.mpr ⟨a,b⟩),.inr ⟨h,by simp,by simpa⟩⟩

def jump (s : Event I) (w : Word I) :=
  if w (left s) = w (right s) then paint s w (w (left s) + 1) else w

theorem triple_jump (s : Event I) (w : Word I) :
    jump s (jump s (jump s w)) = w := by
  by_cases h : w (left s) = w (right s)
  · simpa only [jump,h,ite_true,paint_l,paint_r,paint_paint,
      (show ∀ a : Dye, a + 1 + 1 + 1 = a by decide +kernel)] using
      (show paint s w (w (right s)) = w by rw [← h,paint_same h])
  simp [jump,h]

theorem jump_inj (s : Event I) : Function.Injective (jump s) :=
  fun a b h => by simpa only [triple_jump] using congrArg (fun w => jump s (jump s w)) h

theorem jump_join (s : Event I) (w : Word I) : Join s w (jump s w) := by
  unfold jump
  split
  next h => exact paint_join h ((show ∀ i : Dye, i ≠ i + 1 by decide +kernel) _)
  next h => exact ⟨fun _ _ _ => rfl,.inl ⟨h,rfl,rfl⟩⟩

theorem jump_two (s : Event I) (w : Word I) : Join s w (jump s (jump s w)) := by
  have t := (jump_join s (jump s (jump s w))).rev
  rwa [triple_jump] at t

variable [Fintype I]

def number (w : Word I) (b : Bool) (a : Dye) :=
  (Finset.univ.filter fun i => w (b,i) = a).card

def Balanced (w : Word I) := ∀ a, number w true a = number w false a

theorem modify_one (f g : I → Dye) (k : I) (d : Dye) (h : ∀ i, i ≠ k → f i = g i) :
    (Finset.univ.filter fun i => f i = d).card + (if g k = d then 1 else 0) =
    (Finset.univ.filter fun i => g i = d).card + (if f k = d then 1 else 0) := by
  classical
  have aux (a : I → Dye) :
      (Finset.univ.filter fun i => a i = d).card =
      ((Finset.univ.erase k).filter fun i => a i = d).card + (if a k = d then 1 else 0) := by
    conv => lhs; rw [← Finset.insert_erase (Finset.mem_univ k)]
    rw [Finset.filter_insert]
    split <;> simp_all
  have z : ((Finset.univ.erase k).filter fun i => f i = d) =
      ((Finset.univ.erase k).filter fun i => g i = d) :=
    Finset.filter_congr fun i m => by rw [h i (Finset.mem_erase.mp m).1]
  rw [aux f,aux g,z]
  omega

theorem paint_count (s : Event I) (w : Word I) (a d : Dye) (b : Bool) :
    number (paint s w a) b d + (if w (if b then left s else right s) = d then 1 else 0) =
    number w b d + (if a = d then 1 else 0) := by
  cases b
  · have z := modify_one (fun i => paint s w a (false,i)) (fun i => w (false,i)) s.2 d
      (fun i n => by simp [paint,left,right,n])
    simpa [number,← show right s = (false,s.2) from rfl] using z
  have z := modify_one (fun i => paint s w a (true,i)) (fun i => w (true,i)) s.1 d
    (fun i n => by simp [paint,left,right,n])
  simpa [number,← show left s = (true,s.1) from rfl] using z

theorem Balanced.painting (h : Balanced w) (a : Dye) (e : w (left s) = w (right s)) :
    Balanced (paint s w a) := by
  intro d
  have l := paint_count s w a d true
  have r := paint_count s w a d false
  simp only [ite_true,Bool.false_eq_true,ite_false,e,h d] at l r
  omega

theorem Join.balanced (h : Join s w u) (b : Balanced w) : Balanced u := by
  rcases h.pair with ⟨_,l,r⟩|⟨a,c,_⟩
  · have e : u = w := by
      funext i
      by_cases k : i = left s
      · exact k.symm ▸ l
      by_cases j : i = right s
      · exact j.symm ▸ r
      exact h.remote _ k j
    rwa [e]
  have z : u = paint s w (u (left s)) := by
    funext i
    unfold paint
    split
    next k =>
      rcases k with rfl|rfl
      · rfl
      exact c.symm
    exact h.remote _ (not_or.mp ‹_›).1 (not_or.mp ‹_›).2
  exact z.symm ▸ b.painting _ a

end
end FourColor.Augment.Local.Rails
