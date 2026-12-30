import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneCovers

/-!
# Partial affine planes at composite orders with unit slope differences
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


abbrev Pt (s : ℕ) := ZMod s × ZMod s
abbrev Line (s d : ℕ) := Fin d × ZMod s

def height (i : Fin d) (x : Pt s) := x.2 - (i.val:ZMod s)*x.1

def trace (d : ℕ) (x : Pt s) := univ.image (fun i : Fin d => (i,height i x))

variable {i j : Fin d} {x y : Pt s} {a b : Line s d}

@[simp] theorem trace_mem : a ∈ trace d x ↔ height a.1 x = a.2 := by
  rcases a with ⟨i,u⟩
  simp [trace]

theorem trace_card (x : Pt s) (d : ℕ) : (trace d x).card = d := by
  unfold trace
  rw [card_image_of_injective _ (fun i j he => congrArg Prod.fst he),card_univ,Fintype.card_fin]

def Good (s d : ℕ) := ∀ i j : Fin d, i ≠ j →
  ∃ z : ZMod s, ((i.val:ZMod s) - j.val) * z = 1

theorem positive_diff (hs : d.factorial ∣ s-1) (hs' : 1 ≤ s) (hi : j < i) :
    ∃ z : ZMod s, ((i.val:ZMod s) - j.val) * z = 1 := by
  have hd : i.val - j.val ∣ d.factorial :=
    Nat.dvd_factorial (Nat.sub_pos_of_lt hi) (by omega)
  obtain ⟨t,ht⟩ := hd.trans hs
  have he : (((i.val-j.val)*t+1 : ℕ) : ZMod s) = 0 := by
    rw [← ht,Nat.sub_add_cancel hs',ZMod.natCast_self]
  push_cast [Nat.cast_sub (le_of_lt (show j.val < i.val from hi))] at he
  refine ⟨-(t:ZMod s),?_⟩
  rw [mul_neg,neg_eq_iff_add_eq_zero]
  exact he

theorem factorial_good (hs : d.factorial ∣ s-1) (hs' : 1 ≤ s) : Good s d := by
  intro i j h
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨z,hz⟩ := positive_diff hs hs' h
    exact ⟨-z,by rw [mul_neg,← neg_mul,neg_sub,hz]⟩
  exact positive_diff hs hs' h

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
