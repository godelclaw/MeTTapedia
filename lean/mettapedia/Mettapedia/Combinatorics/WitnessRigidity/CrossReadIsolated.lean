import Mettapedia.Combinatorics.WitnessRigidity.CrossReadEdgeLaw

/-!
# Tests under the three-point law on a free edge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

variable {x : Bits I} {i j : I} {t : ℝ} {S T : Finset I}
variable [Fintype I] {m : Bits I → ℝ}

/-- Conditional on the exterior the two bits have probabilities proportional
to 1−t, t, t, 0 in the order 00, 01, 10, 11. -/
def Isolated (m : Bits I → ℝ) (i j : I) (t : ℝ) :=
  ∀ (x : Bits I) (S : Finset I) (f : Bits I → ℝ), Away i j f →
    (∑ y, if Agrees x y (S ∩ {i,j}) then m y * f y else 0) =
      localMass t x i j S * ∑ y, m y * f y

theorem Isolated.project (h : Isolated m i j t) (x : Bits I) (S : Finset I) :
    cyl m x S = localMass t x i j S * cyl m x (S \ {i,j}) := by
  let f (y : Bits I) : ℝ := if Agrees x y (S \ {i,j}) then 1 else 0
  have ha : Away i j f := by
    intro y z he
    have hh : Agrees x y (S \ {i,j}) ↔ Agrees x z (S \ {i,j}) := by
      unfold Agrees
      refine forall_congr' (fun k => forall_congr' fun hk => ?_)
      have hn := (mem_sdiff.mp hk).2
      simp only [mem_insert,mem_singleton,not_or] at hn
      rw [he k hn.1 hn.2]
    simp only [f,hh]
  have hg (y : Bits I) : Agrees x y S ↔
      Agrees x y (S ∩ {i,j}) ∧ Agrees x y (S \ {i,j}) := by
    constructor
    · exact fun hu => ⟨fun k hk => hu k (mem_inter.mp hk).1,
        fun k hk => hu k (mem_sdiff.mp hk).1⟩
    · intro hu k hk
      by_cases hg : k ∈ ({i,j} : Finset I)
      · exact hu.1 _ (mem_inter.mpr ⟨hk,hg⟩)
      · exact hu.2 _ (mem_sdiff.mpr ⟨hk,hg⟩)
  have he : cyl m x (S \ {i,j}) = ∑ y, m y * f y := by simp [cyl,f,mul_ite]
  rw [he,← h x S f ha]
  apply sum_congr rfl
  intro y _
  rw [hg]
  by_cases hh : Agrees x y (S ∩ {i,j}) <;> simp [hh,f,mul_ite]

theorem Isolated.chances (h : Isolated m i j t) (hn : i ≠ j) :
    Chance m i j (1 + t)⁻¹ ∧ Chance m j i (1 + t)⁻¹ := by
  constructor
  · intro f _ hf
    have he := h (fun _ => false) {i} f hf
    simp [localMass,marginal,Ne.symm hn,Agrees] at he
    refine le_of_eq (Eq.trans (sum_congr rfl fun y _ => ?_) he)
    cases hy : y i <;> simp [Quiet,hy]
  · intro f _ hf
    have he := h (fun _ => false) {j} f
      (fun a b hab => hf a b fun k h₁ h₂ => hab k h₂ h₁)
    simp [localMass,marginal,hn,Agrees] at he
    refine le_of_eq (Eq.trans (sum_congr rfl fun y _ => ?_) he)
    cases hy : y j <;> simp [Quiet,hy]

theorem Isolated.support (h : Isolated m i j t) (hm : Distribution m)
    (hx : m x ≠ 0) (hi : x i = true) : x j ≠ true := by
  intro hj
  have he := h.project x {i,j}
  simp [hi,hj,localMass] at he
  have hb : m x ≤ cyl m x {i,j} := by
    refine le_trans ?_ (single_le_sum (f := fun y => if Agrees x y {i,j} then m y else 0)
      (fun y _ => by split; exact hm.pos _; exact le_rfl) (mem_univ x))
    simp [Agrees]
  exact hx (le_antisymm (hb.trans_eq he) (hm.pos x))

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
