import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthCount

/-!
# Some square tables need logarithmically many binary moves
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
variable {k r : ℕ}
attribute [local instance] shapes

theorem square_lower (h : ∀ R : Fin n → Fin n → Prop, Binary d R) : n ≤ 6*2^d := by
  let Test := Fin n × Fin n → Bool
  have he (f : Test) := h fun i j => f (i,j) = true
  choose g b _ _ hw using he
  let pair (f : Test) := (g f,b f)
  have hh : Function.Injective pair := by
    intro f q eq
    obtain ⟨hl,hr⟩ := Prod.mk.inj eq
    funext x
    rcases x with ⟨i,j⟩
    apply Bool.eq_iff_iff.mpr
    refine (hw f i j).symm.trans (Iff.trans ?_ (hw q i j))
    rw [hl,hr]
  have hc := Fintype.card_le_of_injective pair hh
  simp only [Test,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hc
  have ha := Nat.pow_le_pow_left (bounded d) n
  have hb := hc.trans (Nat.mul_le_mul ha ha)
  rw [← pow_add,← pow_mul] at hb
  have hu := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
  rw [Nat.mul_add,Nat.mul_assoc] at hu
  by_cases hn : n = 0
  · simp [hn]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hn)
  rw [Nat.mul_assoc]
  omega

theorem hard_table (h : 6*2^d < n) :
    ∃ R : Fin n → Fin n → Prop, ¬Binary d R := by
  by_contra hn
  exact h.not_ge (square_lower fun R => Classical.byContradiction fun he => hn ⟨R,he⟩)

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
