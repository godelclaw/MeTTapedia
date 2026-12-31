import MettapediaFourColor.LocalPortOrbitSplit

/-!
# Two binary coordinates for the ten positions

The first coordinate is fixed by the split. A selected arc toggles
the second coordinate. The origin has colour zero, leaving nine
bits in each coordinate.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Decagon
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev Rim := Word 10
abbrev Bits := Fin 10 → F2

def binary (v : Bool) : F2 := if v then 1 else 0
def read (n : ℕ) (i : Fin 10) : F2 :=
  if i = 0 then 0 else binary (n.testBit (i.val-1))

def unpack (n : Fin 512) : Fin 9 → F2 := fun i => binary (n.val.testBit i.val)

theorem bijective : Function.Bijective unpack := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i < 9
    · exact (show ∀ u v, binary u = binary v → u = v
        by decide +kernel) _ _ (congrFun h ⟨i,small⟩)
    have hlt : 512 ≤ 2^i := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt small)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hlt),Nat.testBit_lt_two_pow (y.isLt.trans_le hlt)]
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card]
    rfl

noncomputable def pack (v : Bits) : ℕ :=
  (Equiv.ofBijective _ bijective).symm (v ∘ Fin.succ) |>.val

theorem pack_lt (v : Bits) : pack v < 512 :=
  ((Equiv.ofBijective _ bijective).symm (v ∘ Fin.succ)).isLt

theorem read_pack {v : Bits} (zero : v 0 = 0) : read (pack v) = v := by
  funext i
  cases i using Fin.cases with
  | zero => simp [read,zero]
  | succ i =>
    have h := (Equiv.ofBijective _ bijective).apply_symm_apply (v ∘ Fin.succ)
    simp only [read, Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ, Nat.add_sub_cancel]
    exact congrFun h i

theorem pack_read {n : ℕ} (h : n < 512) : pack (read n) = n := by
  have eq : read n ∘ Fin.succ = unpack ⟨n,h⟩ := by
    funext i
    simp [read,unpack]
  unfold pack
  rw [eq]
  exact congrArg Fin.val ((Equiv.ofBijective _ bijective).symm_apply_apply ⟨n,h⟩)

def xorArc (i j : Fin 10) := (2^i.val-1) ^^^ (2^j.val-1 : ℕ)

theorem xor_lt {x y : ℕ} (u : x < 512) (v : y < 512) : x ^^^ y < 512 :=
  Nat.xor_lt_two_pow (n := 9) u v

theorem arc_lt (i j : Fin 10) : xorArc i j < 512 := by decide +revert +kernel

theorem xor_read (x y : ℕ) :
    read (x ^^^ y) = read x + read y := by
  funext i
  simp only [Pi.add_apply,read,Nat.testBit_xor]
  split
  · simp
  exact (show ∀ u v : Bool, binary (u ^^ v) = binary u + binary v by decide +kernel) _ _

theorem arc_read (i j : Fin 10) : read (xorArc i j) = arcBit i j := by
  funext l
  exact (show ∀ u v l : Fin 10, read (xorArc u v) l = arcBit u v l by decide +kernel) i j l

def track (a x : Ink) := if a.1 = 0 then x.2 else x.1

theorem pack_arc (v : Rim) (a : Ink) (nz : a ≠ 0) (i j : Fin 10) :
    pack (track a ∘ paint v a (arcBit i j)) = pack (track a ∘ v) ^^^ xorArc i j := by
  let u := pack (track a ∘ v)
  have read_eq : ∀ l : Fin 10, l ≠ 0 → read u l = track a (v l) := by
    intro l ne
    cases l using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ l =>
      have h := (Equiv.ofBijective _ bijective).apply_symm_apply ((track a ∘ v) ∘ Fin.succ)
      simp only [read, Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ, Nat.add_sub_cancel]
      exact congrFun h l
  have step : (track a ∘ paint v a (arcBit i j)) ∘ Fin.succ =
      read (u ^^^ xorArc i j) ∘ Fin.succ := by
    funext l
    rw [xor_read,arc_read]
    simp only [Function.comp_apply,Pi.add_apply,read_eq l.succ (Fin.succ_ne_zero _),paint]
    exact (show ∀ a : Ink, a ≠ 0 → ∀ x : Ink, ∀ b : F2,
      track a (if b = 0 then x else x+a) = track a x + b by decide +kernel) _ nz _ _
  refine Eq.trans ?_ (pack_read (xor_lt (pack_lt _) (arc_lt i j)))
  unfold pack
  rw [step]
  rfl

end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Decagon
