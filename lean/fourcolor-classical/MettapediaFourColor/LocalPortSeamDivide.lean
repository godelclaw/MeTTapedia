import MettapediaFourColor.LocalPortSeamFour

/-!
# An alternating test around the pivot

Mark just the second and fourth of four selected positions. In
a planar disk the marked pair and the unmarked pair cannot each
be connected in their own region. No proper four-colouring of
the disk is needed for this cut argument.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}

variable {n : ℕ} [NeZero n] {v : Fin n → W} {l m : Fin n}

variable {K : SimpleGraph W} {r : Fin 4 ↪o Fin n}

theorem separate (disk : Divides K v) (f : W → F2)
    (marks : ∀ i, f (v i) ≠ 0 ↔ i = r 1 ∨ i = r 3)
    (via : ∀ g : W → F2, (∀ ⦃i j⦄, K.Adj i j → f i = f j → g i = g j) →
      g (v (r 0)) = g (v (r 2)) ∧ g (v (r 1)) = g (v (r 3))) : False := by
  have a : r 0 < r 1 := r.strictMono (by decide)
  have d : r 1 < r 2 := r.strictMono (by decide)
  have e : r 2 < r 3 := r.strictMono (by decide)
  have gap (i : Fin n) (lo : r 1 < i) (hi : i ≤ r 2) : f (v i) = 0 :=
    not_not.mp fun no => ((marks i).mp no).elim (fun h => by omega) (fun h => by omega)
  have next (i : Fin n) (h : i < r 2) : i < i + 1 ∧ i + 1 ≤ r 2 := by
    have ne : i.val + 1 < n := by omega
    have val : (i+1).val = i.val + 1 := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),Nat.mod_eq_of_lt ne]
    omega
  let p (i) : Ink := (0,f i)
  have read (x) : bit (ink 2) (p x) = f x := bit_eq _
  have jump : Turn (p ∘ v) (ink 2) (r 1) := by
    simp only [Turn,Function.comp_apply,read,gap _ (next _ d).1 (next _ d).2]
    exact (marks _).mpr (.inl rfl)
  obtain ⟨j,ne,hit,g,flat,side⟩ := disk p _ _ jump
  obtain ⟨even,odd⟩ := via g fun i j h t => flat h (by rw [read,read,t])
  have eq₀ : between (r 1) j (r 0) ↔ between (r 1) j (r 2) := by
    rw [← side,← side,even]
  have eq₁ : between (r 1) j (r 1) ↔ between (r 1) j (r 3) := by
    rw [← side,← side,odd]
  unfold between at eq₀ eq₁
  have lo : r 1 < j := by omega
  have hi : j < r 2 := by omega
  apply hit
  simp only [Function.comp_apply,read,gap _ lo hi.le,
    gap _ (lo.trans (next _ hi).1) (next _ hi).2]


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
