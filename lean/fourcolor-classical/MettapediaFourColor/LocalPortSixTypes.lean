import MettapediaFourColor.LocalPortMomentShort

/-!
# Four colours on a proper hexagonal rim

The six differences are the six spoke colours in the cubic graph.
If the centre cannot be refilled, every colour appears on the rim.
Up to renaming there are twenty such words. We identify them just by
which nonconsecutive corners agree.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Six
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}

def change (w : Word 6) (i : Fin 6) := w i + w (i + 1)

/-- The two indicated spokes carry one colour, the other four another. -/
def PairAt (w : Word 6) (i j : Fin 6) : Prop :=
  ∀ a b, change w a = change w b ↔ ((a = i ∨ a = j) ↔ (b = i ∨ b = j))

private def test (w : Word 6) (i j : Fin 6) (n : ℕ) :=
  if w i = w j then n else 0

def signature (w : Word 6) :=
  test w 0 2 2 + test w 0 3 4 + test w 0 4 8 +
  test w 1 3 64 + test w 1 4 128 + test w 1 5 256 +
  test w 2 4 1024 + test w 2 5 2048 + test w 3 5 8192

/-- Entries in lexicographic order of the normalised change words,
naming their colours 1,2,3 in order of first appearance. -/
def signatures : Fin 20 → ℕ :=
  ![66,8194,258,1034,130,9216,1280,264,8200,2056,
    2176,8320,72,1088,2112,8512,132,2052,260,1028]

def entry (w : Word 6) (i : Fin 20) : ℤ :=
  if signature w = signatures i then 1 else 0

def frequency (S : Finset (W → Ink)) (z : Fin 6 → W) (i : Fin 20) : ℤ :=
  ∑ p ∈ S, entry (p ∘ z) i

theorem fixed_entry (x y : Ink) (i : Fin 20) :
    entry (fix x y ∘ w) i = entry w i := by
  simp only [entry,signature,test,Function.comp_apply,(fix_inj x y).eq_iff]

private theorem diff (x y a b c d : Ink) :
    fix x y a + fix x y b = fix x y c + fix x y d ↔ a+b = c+d := by
  revert x y a b c d
  decide +kernel

theorem fixed_pair (x y : Ink) (i j : Fin 6) :
    PairAt (fix x y ∘ w) i j ↔ PairAt w i j := by
  simp only [PairAt,change,Function.comp_apply,diff]

theorem reduce (P : Word 6 → Prop)
    (inv : ∀ (x y : Ink) (v : Word 6), P (fix x y ∘ v) → P v)
    (small : ∀ x y z t : Ink, let v : Word 6 := ![0,(0,1),x,y,z,t]
      Proper v → Full v → P v) (ok : Proper w) (all : Full w) : P w := by
  let v := fix (w 0) (w 1) ∘ w
  obtain ⟨good,cov,a,b,_⟩ := fixed_word w ok all
  have eq : ![0,(0,1),v 2,v 3,v 4,v 5] = v := by
    funext j
    fin_cases j
    · exact a.symm
    · exact b.symm
    all_goals rfl
  have f := small (v 2) (v 3) (v 4) (v 5)
  dsimp only at f
  rw [eq] at f
  exact inv _ _ _ (f good cov)

theorem frequency_nonneg (S : Finset (W → Ink)) (z : Fin 6 → W) (i : Fin 20) :
    0 ≤ frequency S z i :=
  Finset.sum_nonneg fun _ _ => by unfold entry; split <;> decide

theorem witness {i : Fin 20} (yes : 0 < frequency S z i) :
    ∃ p ∈ S, signature (p ∘ z) = signatures i := by
  by_contra! no
  exact yes.ne (Finset.sum_eq_zero fun p h => ite_eq_right (no p h)).symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Six
