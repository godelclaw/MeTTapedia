import Mettapedia.Combinatorics.WitnessRigidity.PercentCornerBound

/-!
# The overlap penalty on private splits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass RereadGap
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B}
variable {u v : J → I} {r : ℕ} {t : ℝ}

variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] {C : ℝ}

/-- The chosen matching may depend on the input. On its shared edges
every used pair must force zero on each observed endpoint. -/
structure Test (edge : I → I → Prop) (L : Reader I A) (R : Reader I B) (E : A → B → Prop)
    (p : Bits I → A) (s : Bits I → B) (m : Bits I → ℝ)
    (t : ℝ) (r : ℕ) (u v : J → I) (x : Bits I) : Prop where
  split : Matching edge L R (p x) (s x) u v
  empty : ∀ j, x (u j) = false ∧ x (v j) = false
  guard : Guard L R E u v r
  extend : ∀ j, ExtendsZero m (u j) (v j) t
  reversible : ∀ j, Reversible m (u j) (v j) (1+t)⁻¹

/-- Each of the two crossed pairs may share up to r tested endpoints.
Unseen opposite bits cost a factor 1/(1-t) each, including on inputs
where a reader's set changes. No common partition is assumed. -/
theorem density_on {F : Bits I → I → I → Prop} (h : Slice edge L R E p s w)
    (hloc : ∀ x, w x ≠ 0 → Sound (F x) L R (around E (p x) (s x)))
    (hc : Costed p s w C) (hm : Distribution m) (hw : ∀ y, w y ≤ m y)
    (hp : Determines L p w) (hs : Determines R s w) (ht : 0 ≤ t) (hl : t < 1)
    (ha : ∀ x, w x ≠ 0 → ∃ u v : J → I, Test (F x) L R E p s m t r u v x) :
    (∑ x, w x)^3 * (1+t)^Fintype.card J * (1-t)^(2*r) ≤ C^2 := by
  have hn := sub_pos.mpr hl
  rw [← le_div_iff₀ (by positivity : 0 < (1-t)^(2*r)),
    ← le_div_iff₀ (by positivity : 0 < (1+t)^Fintype.card J),div_right_comm,
    div_eq_mul_inv (C^2),← inv_pow,mul_div_assoc]
  apply h.density hc (by positivity)
  intro x hx
  obtain ⟨u,v,hh⟩ := ha x hx
  refine ⟨fun y => if Partners E p s w x y then w y else 0,?_,?_,?_⟩
  · intro y
    dsimp only
    split
    · exact h.pos _
    · exact le_rfl
  · intro y hy
    simp [hy]
  · rw [le_div_iff₀ (by positivity : 0 < (1-t)^(2*r)),mul_comm]
    exact around.bound h (hloc x hx) hm hw hp hs hx ht hl.le hh.extend hh.split
      hh.guard hh.empty hh.reversible

theorem density (h : Slice edge L R E p s w)
    (hc : Costed p s w C) (hm : Distribution m) (hw : ∀ y, w y ≤ m y)
    (hp : Determines L p w) (hs : Determines R s w) (ht : 0 ≤ t) (hl : t < 1)
    (ha : ∀ x, w x ≠ 0 → ∃ u v : J → I, Test edge L R E p s m t r u v x) :
    (∑ x, w x)^3 * (1+t)^Fintype.card J * (1-t)^(2*r) ≤ C^2 :=
  density_on (F := fun _ => edge) h (fun _ _ => around.sound h.toSound _ _) hc hm hw hp hs ht hl ha

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
