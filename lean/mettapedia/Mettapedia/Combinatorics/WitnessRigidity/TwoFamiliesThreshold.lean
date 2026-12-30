import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesMinimum

/-!
# The exact finite row threshold transferred to monotone terms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

variable [Fintype I] [Fintype J] {B A : Finset (I ⊕ I × J)}
variable {D' : Finset (Finset (I ⊕ I × J))} {c q : ℕ}

theorem compressed_width (n k u c : ℕ) :
    n+k*(c+1) ≤ n+u*(c+1)+c ↔ k ≤ u := by
  constructor
  · intro h
    by_contra! hh
    have := Nat.mul_le_mul_right (c+1) (show u+1 ≤ k by omega)
    rw [add_mul,one_mul] at this
    omega
  intro h
  have := Nat.mul_le_mul_right (c+1) h
  omega

theorem weighted_two_iff (hj : Fintype.card J = c+2) (hi : 2 ≤ Fintype.card I)
    (h : ArrayCovers G 2) (hu : 2 ≤ u) (m : ℕ) :
    (∃ H : Finset (Finset (I ⊕ I × J)), Agrees (code J G) H 2 ∧ H.card ≤ m ∧
       ∀ A ∈ H, A.card ≤ Fintype.card I + u*(c+1)+c) ↔
      arrayMinimum I u ≤ m := by
  rw [rewrite_iff h le_rfl hj]
  simp_rw [compressed_width]
  constructor
  · rintro ⟨H,he,hc,hw⟩
    exact (he.at_least hw).trans hc
  intro hm
  obtain ⟨H,he,hc,hw⟩ := array_min hi hu
  exact ⟨H,he,hc.le.trans hm,hw⟩

omit [Fintype J] in
theorem finite_bounds (hi : 2 ≤ Fintype.card I) (hu : 2 ≤ u) :
    let m := arrayMinimum I u
    let n := Fintype.card I
    n.choose 2 ≤ m * u.choose 2 ∧ n ≤ capacityTwo m ∧
    Circle.Admissible m n (m*u) ∧
    (∀ k, 0 < k → k+1 ≤ m/2 → n * Circle.tilt m k k ≤
      1 + (m : ℝ) * u * Circle.slope m k) ∧
    (∀ t, 2 ≤ t → n ≤ t*(u/2) → m ≤ limit n u + t.choose 2 + 1) := by
  obtain ⟨G,hg,he,hw⟩ := array_min hi hu
  dsimp only
  rw [← he]
  refine ⟨hg.row_cap hw,hg.two_bound,hg.threshold (by omega) hw,fun _ => hg.linear hw,?_⟩
  intro t ht hn
  obtain ⟨H,hh,hc,hH⟩ := of_groups hi (feasible hi hu) ht hn
  exact he.le.trans ((hh.at_least hH).trans hc)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
