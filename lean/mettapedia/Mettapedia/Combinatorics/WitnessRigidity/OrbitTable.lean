import Mettapedia.Combinatorics.WitnessRigidity.OrbitTernary

/-!
# A table selected by linear readings

There is no polynomial restriction on the table or its index set.
Only its choice of row is constrained. All sign-centred rows witness
the same lower bound on the number of distinct entries in that row.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Orbit
open Finset Module Cross Cross.Ternary
variable {I Y Z : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {M : Word I →ₗ[F] Z}

open Real

variable [Fintype I] [DecidableEq Y] {W : Type*} [Fintype W]

theorem row (T : Z → W → Y)
    (test : ∀ x, legal x ↔ ∃ z, eval d L B x = T (M x) z) (g : signs c) :
    (2 - √2) * (((Fintype.card I - finrank F M.range : ℕ) : ℝ) * log 3)
      ≤ log #(univ.image (T (M c))) := by
  classical
  let G := univ.filter (fun x => legal x ∧ M x = M c)
  have p : OnSlice d L B M c := by
    intro x a y n i j e
    obtain ⟨z,h⟩ := (test x).mp a
    apply n
    exact (test y).mpr ⟨z,by rw [← e,h,i,j]⟩
  have t := on_slice p g G (fun _ a b => mem_filter.mpr ⟨mem_univ _,a,b⟩)
  have u : G.image (eval d L B) ⊆ univ.image (T (M c)) := by
    intro y a
    obtain ⟨x,b,rfl⟩ := mem_image.mp a
    obtain ⟨l,i⟩ := (mem_filter.mp b).2
    obtain ⟨z,h⟩ := (test x).mp l
    exact mem_image.mpr ⟨z,mem_univ _,by rw [← i,h]⟩
  have l : legal c := by
    intro i
    exact (by decide : ∀ a : F × F, a.1 + a.2 ≠ 0 → a ≠ (1,2) ∧ a ≠ (2,1)) _ (g i)
  have n : 0 < #(G.image (eval d L B)) :=
    card_pos.mpr ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,l,rfl⟩)⟩
  exact t.trans (log_le_log (by exact_mod_cast n) (by exact_mod_cast card_le_card u))

omit [DecidableEq Y] in
theorem table (T : Z → W → Y)
    (test : ∀ x, legal x ↔ ∃ z, eval d L B x = T (M x) z) :
    3 ^ (41*(Fintype.card I - finrank F M.range)) ≤ Fintype.card W ^ 70 := by
  classical
  let c : Word I := fun _ => (0,1)
  have g : signs c := by intro i; simp [c]
  have ok : legal c := by intro i; change ((0,1) : F × F) ≠ _ ∧ ((0,1) : F × F) ≠ _; decide
  obtain ⟨z,_⟩ := (test c).mp ok
  have n : 0 < #(univ.image (T (M c))) := card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ z)⟩
  apply (integer n (row T test g)).trans
  exact Nat.pow_le_pow_left (card_image_le.trans_eq card_univ) _

omit [DecidableEq Y] in
theorem trits {k : ℕ} (T : Z → (Fin k → F) → Y)
    (test : ∀ x, legal x ↔ ∃ z, eval d L B x = T (M x) z) :
    41 * (Fintype.card I - finrank F M.range) ≤ 70 * k := by
  have t := table T test
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul,mul_comm k 70] at t
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp t

end Mettapedia.Combinatorics.WitnessRigidity.Orbit
