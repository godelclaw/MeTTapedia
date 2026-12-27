import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalEvents

/-!
# Ordered samples, repeated vertices and monochromatic edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

variable {k N : ℕ} {r : Counts V A} {z : (V → A) → ℤ}
variable {G : SimpleGraph V} {Ω : Type*} {D : System Ω A} {m : Ω → ℕ}
variable {read : Finset V → (V → A) → Ω}

theorem Legal.sample [DecidableEq A] {I : Type*} [Fintype I] (hz : Legal G k z)
    (hi : Fintype.card I ≤ k) (v : I → V) (c : I → A) :
    0 ≤ ∑ a, if (fun i => a (v i)) = c then z a else 0 := by
  let s := univ.image v
  let f := fun a : V → A => if (fun i => a (v i)) = c then (1 : ℤ) else 0
  have hs : s.card ≤ k := card_image_le.trans (card_univ.trans_le hi)
  have he : Local s f := by
    intro a b hab
    have hh : (fun i => a (v i)) = (fun i => b (v i)) :=
      funext fun i => hab _ (mem_image_of_mem v (mem_univ i))
    simp only [f,hh]
  simpa only [test,f,mul_ite,mul_one,mul_zero] using hz.price_nonneg hs he
    (fun a _ => by unfold f; split <;> decide)

omit [Fintype V] in
theorem pair_size (h : 2 ≤ k) (x y : V) : ({x,y} : Finset V).card ≤ k :=
  (card_insert_le _ _).trans (by simpa)

theorem Legal.edge [DecidableEq A] (hz : Legal G k z) (hk : 2 ≤ k) {x y : V} (h : G.Adj x y) :
    (∑ a, if a x = a y then z a else 0) = 0 := by
  let f := fun a : V → A => if a x = a y then (1 : ℤ) else 0
  have he : Local {x,y} f := by
    intro a b hab
    simp only [f,hab x (by simp),hab y (by simp)]
  have hn : ∀ a, Proper G {x,y} a → f a = 0 := by
    intro a ha
    exact ite_eq_right (ha x (by simp) y (by simp) h)
  simpa only [test,f,mul_ite,mul_one,mul_zero] using hz.price_zero (pair_size hk x y) he hn

/-- The signed extension for the six-sample problem, in the same integer
units as the lookup table and supported in a Hamming ball of radius six. -/
theorem six_samples (hg : 9 ≤ G.egirth)
    {D : System Ω (Fin 3)} (hc : Captures D 6 V ShortHinge.Nine)
    {m : Ω → ℕ} (ht : Table D m) (d : V → Fin 3) :
    ∃ z : (V → Fin 3) → ℤ, Sparse d (radius 6) z ∧ (∑ a, z a) = (m D.empty : ℤ) ∧
      0 < ∑ a, z a ∧
      (∀ (v : Fin 6 → V) (c : Fin 6 → Fin 3),
        0 ≤ ∑ a, if (fun i => a (v i)) = c then z a else 0) ∧
      ∀ x y, G.Adj x y → (∑ a, if a x = a y then z a else 0) = 0 := by
  obtain ⟨view,hr⟩ := hc (ShortHinge.clip G 4) (ShortHinge.nine hg) G
    (fun _ _ => ShortHinge.one G (by decide))
  obtain ⟨z,he,hs,hz⟩ := legal_table (read := view) hr ht d
  exact ⟨z,hs,he,hz.positive,fun v c => hz.sample (I := Fin 6) (by simp) v c,fun _ _ => hz.edge (by decide)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
