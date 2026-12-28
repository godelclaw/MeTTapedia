import Mettapedia.Combinatorics.WitnessRigidity.PrefixPolynomial
import Mettapedia.Combinatorics.WitnessRigidity.IsolationList

/-!
# The lower bound admits universal lists within its size hypothesis
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula.Scale
open Finset CrossRead ProbeProjection.Rows Isolation SkipProgram
open scoped Classical

noncomputable section

variable {v n : ℕ}

theorem length_min (hn : 64 ≤ n) : 16 * (n+2) ≤ length v n := by
  have he : 6 ≤ height n := by
    have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) (y := 5) (x := n)).mpr
      (by norm_num; omega)
    exact this
  have hs : 1+n*3 ≤ slots v n := by unfold slots capacity budget; omega
  apply le_trans _ (Nat.mul_le_mul hs (by omega : 8 ≤ height n + 2))
  omega

theorem menu_size (hn : 64 ≤ n) :
    Fintype.card (Menu n (length v n)) ≤ length v n ^ 2 := by
  have hl := length_min (v := v) hn
  simp only [Menu,Fintype.card_prod,Fintype.card_fin,sq]
  calc
    _ ≤ (n+2) * (8 * (2 * length v n)) := by gcongr; omega
    _ = 16 * (n+2) * length v n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hl

theorem menu (e : Header n) :
    ∃ F : Menu n (length v n) → Finset (Bits (Fin n)),
      (∀ j, Affine (F j)) ∧ Valid (sat e (slots v n)) F := by
  have hx : Fintype.card (Bits (Addresses v n)) ≤ 2 ^ length v n := by
    simp [Bits,length]
  have hu := universal hx (sat e (slots v n))
  rw [Fintype.card_fin] at hu
  exact hu

/-- A list can be valid on the entire domain, even though finding a
successful index on the satisfiable inputs requires exponentially many states. -/
theorem nonvacuous :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let v := m + m
      let n := labels v ^ 2
      Nonempty (Header n) ∧ length v n ≤ 6000 * v * labels v ^ 6 ∧
      Fintype.card (Menu n (length v n)) ≤ length v n ^ 2 ∧
      ∀ e : Header n, ∃ F : Menu n (length v n) → Finset (Bits (Fin n)),
        (∀ j, Affine (F j)) ∧ Valid (sat e (slots v n)) F ∧
        ∀ (Q : Type) [Fintype Q] (M : Machine (Addresses v n) Q)
          (out : Q → Menu n (length v n)),
          Solves M out (dom e (slots v n)) (sat e (slots v n)) F (v/10000) →
          2^(v/D) ≤ Fintype.card Q := by
  obtain ⟨D,hD,hd⟩ := two_scales
  obtain ⟨m₀,h₀⟩ := hd 2
  refine ⟨D,hD,m₀ + 256,?_⟩
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := (h₀ m (by omega)).2
  have hl := large_label (show 2^8 ≤ m+m by norm_num; omega)
  have hn : 64 ≤ labels (m+m)^2 := Nat.pow_le_pow_left hl 2
  refine ⟨h₁,h₂,menu_size hn,fun e => ?_⟩
  obtain ⟨F,hF,hv⟩ := menu (v := m+m) e
  exact ⟨F,hF,hv,fun Q _ M out => h₃ _ Q (menu_size hn) e F M out⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula.Scale
