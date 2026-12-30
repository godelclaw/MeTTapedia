import Mettapedia.Combinatorics.WitnessRigidity.NibbleGrid

/-!
# The grid gives degree d and pair degree at most one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


def AtMostOne [Fintype E] (H : E → Finset V) (v u : V) :=
  (star H v ∩ star H u).card ≤ 1

theorem one_of_unique [Fintype E] {H : E → Finset V}
    (h : ∀ x y, x ∈ star H v → x ∈ star H u → y ∈ star H v → y ∈ star H u → x = y) :
    AtMostOne H v u := by
  apply card_le_one.mpr
  intro x hx y hy
  exact h x y (mem_inter.mp hx).1 (mem_inter.mp hx).2 (mem_inter.mp hy).1 (mem_inter.mp hy).2

namespace Grid

variable {d : ℕ} [NeZero d]

variable {x y : Word k d} {a b : Line k d} {i : Fin k}

theorem fixes (hx : x ∈ star axes a) (hi : i ≠ a.val.1) : x i = a.val.2 i := by
  rw [axes_star] at hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact Function.update_of_ne hi _ _

theorem linear (a b : Line k d) (h : a ≠ b) :
    AtMostOne axes a b := by
  apply one_of_unique
  intro x y hx hx' hy hy'
  have hn : a.val.1 ≠ b.val.1 := by
    intro he
    apply h
    exact (axes_mem.mp (star_mem.mp hx)).symm.trans
      ((congrArg (project x) he).trans (axes_mem.mp (star_mem.mp hx')))
  funext i
  by_cases hi : i = a.val.1
  · have hh : i ≠ b.val.1 := hi.symm ▸ hn
    exact (fixes hx' hh).trans (fixes hy' hh).symm
  exact (fixes hx hi).trans (fixes hy hi).symm

theorem regular (hk : 0 < k) (d : ℕ) [NeZero d] :
    Regular (axes (k := k) (d := d)) k d (1/d) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  refine ⟨hk,hd,by positivity,axes_card,?_,?_⟩
  · intro a
    rw [axes_star,card_image_of_injective _ (through_inj a),card_univ,Fintype.card_fin]
  intro a b h
  rw [div_mul_cancel₀ _ hd.ne']
  have hh := Nat.cast_le (α := ℝ) |>.mpr (show _ ≤ 1 from linear a b h)
  rw [Nat.cast_one] at hh
  exact hh

end Grid

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
