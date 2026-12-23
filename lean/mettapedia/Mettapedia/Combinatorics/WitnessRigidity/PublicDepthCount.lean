import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthAll

/-!
# Counting binary games of bounded depth
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
variable {k r : ℕ}
@[instance_reducible] def shapes : (d : ℕ) → Fintype (Shape d)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | d+1 =>
    let _ := shapes d
    inferInstanceAs (Fintype (Bool × Shape d × Shape d))

attribute [local instance] shapes

theorem count (d : ℕ) : 2 * Fintype.card (Shape d) = 6^(2^d) := by
  induction d with
  | zero => decide
  | succ d ih =>
    let e : Shape (d+1) ≃ Bool × Shape d × Shape d := Equiv.refl _
    rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,
      pow_succ (2 : ℕ),pow_mul,← ih,pow_two]
    ac_rfl

theorem bounded (d : ℕ) : Fintype.card (Shape d) ≤ 2^(3*2^d) := by
  rw [pow_mul]
  have h := Nat.pow_le_pow_left (show 6 ≤ 2^3 by decide) (2^d)
  rw [← count] at h
  omega

theorem identity_lower (h : Binary d (fun i j : Fin n => i = j)) :
    n ≤ 2^(3*2^d) := by
  obtain ⟨g,b,_,_,he⟩ := h
  have hh : Function.Injective g := by
    intro i j hj
    apply (he i j).mp
    rw [hj]
    exact (he j j).mpr rfl
  simpa using (Fintype.card_le_of_injective g hh).trans (bounded d)

theorem powers_lower (h : Binary d (fun (i : Fin n) (s : Set (Fin n)) => i ∈ s)) :
    n ≤ 3*2^d := by
  obtain ⟨g,b,_,_,he⟩ := h
  have hh : Function.Injective b := by
    intro s t ht
    ext i
    exact (he i s).symm.trans ((show _ ↔ Joint Eq (interpret (g i)) (interpret (b t)) by
      rw [ht]).trans (he i t))
  have hu := (Fintype.card_le_of_injective b hh).trans (bounded d)
  rw [Fintype.card_set,Fintype.card_fin] at hu
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
