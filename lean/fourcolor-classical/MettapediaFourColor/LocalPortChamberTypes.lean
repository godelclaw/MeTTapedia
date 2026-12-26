import MettapediaFourColor.LocalPortSixProbes

/-!
# Two adjacent centres inside a hexagonal boundary

The two new vertices see arcs 0123 and 3450 respectively. A
completion chooses distinct missing colours on these arcs. There
are eighteen proper boundary words up to relabelling that forbid
this choice. A word can forbid it even with only three colours.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Six (signature PairAt cuts cuts_valid fixed_pair)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}

def Fill (w : Word 6) :=
  ∃ x y : Ink, x ≠ y ∧
    x ≠ w 0 ∧ x ≠ w 1 ∧ x ≠ w 2 ∧ x ≠ w 3 ∧
    y ≠ w 3 ∧ y ≠ w 4 ∧ y ≠ w 5 ∧ y ≠ w 0

instance (w : Word 6) : Decidable (Fill w) := by unfold Fill; infer_instance

/-- Signatures in lexicographic order of corner colours named in
order of first occurrence, beginning with 010123. -/
def signatures : Fin 18 → ℕ :=
  ![66,1290,8322,130,258,2180,1284,2120,9536,1088,2112,264,2056,
    8200,2176,8320,1280,9216]

def entry (w : Word 6) (i : Fin 18) : ℤ :=
  if signature w = signatures i then 1 else 0

def frequency (S : Finset (W → Ink)) (z : Fin 6 → W) (i : Fin 18) : ℤ :=
  ∑ p ∈ S, entry (p ∘ z) i

theorem fixed_entry (x y : Ink) (i : Fin 18) :
    entry (fix x y ∘ w) i = entry w i := by
  have formula (v : Word 6) : signature v = (if v 0 = v 2 then 2 else 0) +
      (if v 0 = v 3 then 4 else 0) +
      (if v 0 = v 4 then 8 else 0) +
      (if v 1 = v 3 then 64 else 0) +
      (if v 1 = v 4 then 128 else 0) +
      (if v 1 = v 5 then 256 else 0) +
      (if v 2 = v 4 then 1024 else 0) +
      (if v 2 = v 5 then 2048 else 0) +
      (if v 3 = v 5 then 8192 else 0) := rfl
  simp only [entry,formula,Function.comp_apply,(fix_inj x y).eq_iff]

theorem reduce (P : Word 6 → Prop)
    (inv : ∀ (x y : Ink) (v : Word 6), P (fix x y ∘ v) → P v)
    (small : ∀ x y z t : Ink, let v : Word 6 := ![0,(0,1),x,y,z,t]
      Proper v → ¬ Fill v → P v) (ok : Proper w) (all : ¬ Fill w) : P w := by
  let v := fix (w 0) (w 1) ∘ w
  have good : Proper v := fun i e => ok i (fix_inj _ _ e)
  have no : ¬ Fill v := by
    rintro ⟨x,y,h⟩
    obtain ⟨a,rfl⟩ := fix_surj (w 0) (w 1) x
    obtain ⟨b,rfl⟩ := fix_surj (w 0) (w 1) y
    apply all
    exact ⟨a,b,by simpa only [v,Function.comp_apply,ne_eq,(fix_inj _ _).eq_iff] using h⟩
  have eq : ![0,(0,1),v 2,v 3,v 4,v 5] = v := by
    funext j
    fin_cases j
    · exact (fix_first _ _).symm
    · exact (fix_next (show w 0 ≠ w 1 by simpa using ok 0)).symm
    all_goals rfl
  have f := small (v 2) (v 3) (v 4) (v 5)
  dsimp only at f
  rw [eq] at f
  exact inv _ _ _ (f good no)

theorem frequency_nonneg (S : Finset (W → Ink)) (z : Fin 6 → W) (i : Fin 18) :
    0 ≤ frequency S z i :=
  Finset.sum_nonneg fun _ _ => by unfold entry; split <;> decide

theorem witness {i : Fin 18} (yes : 0 < frequency S z i) :
    ∃ p ∈ S, signature (p ∘ z) = signatures i := by
  by_contra! no
  exact yes.ne (Finset.sum_eq_zero fun p h => ite_eq_right (no p h)).symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
