import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceLedger

/-!
# Forty rectangles from two explicit finite checks

The reduction works with the original input words, allowing unused
labels and rectangles that contain cells outside their forced squares.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

variable {K : Type*} [Fintype K] (P : Split six K)

theorem payoff (S : Finset D) (size : S.card = 3)
    (lo : ∀ i b, 3 ≤ P.num i b)
    (hi : ∀ r ∉ S, ∀ b, ∃ U : Finset Word, U.card = 4 ∧ P.clique S r b U) :
    42 ≤ Fintype.card K := by
  let f := fun i => P.num i true + P.num i false
  have a : ∑ i ∈ S, 6 ≤ ∑ i ∈ S, f i :=
    sum_le_sum fun i _ => Nat.add_le_add (lo i true) (lo i false)
  have four (i : D) (h : i ∉ S) (b : Bool) : 4 ≤ P.num i b := by
    obtain ⟨U,hu,hc⟩ := hi i h b
    rw [← hu]
    exact P.needed h hc
  have c : ∑ i ∈ Sᶜ, 8 ≤ ∑ i ∈ Sᶜ, f i := by
    apply sum_le_sum
    intro i hi
    have e := mem_compl.mp hi
    exact Nat.add_le_add (four i e true) (four i e false)
  rw [sum_const,size,smul_eq_mul] at a
  rw [sum_const,card_compl,size,show Fintype.card D = 6 by rfl,smul_eq_mul] at c
  have t := Nat.add_le_add a c
  rw [sum_add_sum_compl] at t
  exact t.trans P.count

theorem translate (H : Local P) (i : D) (hi : i ∈ stable (data P H)) (a : regular P i) :
    raw P i = (data P H i).excess + 752 := by
  have q := H.three i a
  rw [Axis.excess,ite_eq_left (mem_filter.mp hi).2]
  exact (Nat.sub_add_cancel q).symm

theorem lower (H : Local P) (tests : Triangles P) : 40 ≤ Fintype.card K := by
  by_contra! h
  have B := book P H (by omega)
  obtain ⟨i,u,j,v,k,w,e,f,g,a,b,t⟩ := B.cheapest
  have r := sides_three P H i (B.three i) u
  have s := sides_three P H j (B.three j) v
  have z := sides_three P H k (B.three k) w
  have := translate P H i u r
  have := translate P H j v s
  have := translate P H k w z
  have c := tests i j k e f g r s z (by omega) (by omega) (by omega)
  have := payoff P {i,j,k} (by simp [e,f,g]) B.three c
  omega

/-- A direct form for the original rectangle-indexed statement. -/
theorem rectangles (m : ℕ) (A B : Fin m → Finset Word) (c : Fin m → D)
    (sep : ∀ k, ∀ a ∈ A k, ∀ b ∈ B k, a (c k) ≠ b (c k))
    (cover : ∀ a b, parity a = true → parity b = false → ∃! k, a ∈ A k ∧ b ∈ B k) :
    let Q : Split six (Fin m) :=
      ⟨A,B,c,sep,fun x hx y hy => cover x y ((mem_words _ _).mp hx) ((mem_words _ _).mp hy)⟩
    Local Q → Triangles Q → 40 ≤ m := by
  intro Q H T
  simpa using lower Q H T

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
