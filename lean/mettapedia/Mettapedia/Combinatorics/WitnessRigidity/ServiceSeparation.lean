import Mettapedia.Combinatorics.WitnessRigidity.ServicePadding

/-!
# Detecting a price violation at an integral feasible capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}
variable {Y' : Type*} [Preorder Y'] {d' : X → Y'} {s' : Z → Y'}
variable {r' : X → ℚ} {w' : Z → ℚ}

omit [Fintype X] [Fintype Z] in
theorem repeat_extends (he : Extends d s d' s') (n : ℕ) :
    Extends (repeatMap n d) (repeatMap n s) (repeatMap n d') (repeatMap n s') :=
  fun x z h i => he (x i) (z i) (h i)

omit [Fintype X] in
theorem weight_prepend (r : X → ℚ) (x i : X) (n : ℕ) :
    weight (n+1) r (Fin.cons x (fun _ => i)) = r x * (r i)^n := by
  simp [weight,Fin.prod_univ_succ]

theorem Profile.pad (h : Profile d s r w) (he : Extends d s d' s')
    (h' : Profile d' s' r' w')
    {x i : X} {z j : Z} (hxz : d' x ≤ s' z) (hij : d i ≤ s j)
    (hi : r i = w j) (n : ℕ) {k : ℚ} (hk : 0 ≤ k)
    (hx : k < r x*(w j)^n) (hz : w z*(w j)^n < k) :
    excess (weight (n+1) w') k < excess (weight (n+1) w) k := by
  let a : Fin (n+1) → X := Fin.cons x (fun _ => i)
  let b : Fin (n+1) → Z := Fin.cons z (fun _ => j)
  have ht : repeatMap (n+1) d' a ≤ repeatMap (n+1) s' b := by
    intro t
    cases t using Fin.cases
    · simpa [repeatMap,a,b] using hxz
    simpa [repeatMap,a,b] using he i j hij
  refine (h.power _).decrease (repeat_extends he _) (h'.power _) hk ?_ ?_ ht
  · simpa only [a,weight_prepend,hi] using hx
  simpa only [b,weight_prepend] using hz

def Visible (X : Type*) (Z : Type*) [Fintype X] [Fintype Z] (w w' : Z → ℚ) (n : ℕ) :=
  ∃ k : ℕ, 0 < k ∧ Fintype.card (Fin n → X) ≤ Fintype.card (Fin n → Z)*k ∧
    excess (weight n w') k < excess (weight n w) k

theorem Profile.amplify (h : Profile d s r w) (he : Extends d s d' s')
    (h' : Profile d' s' r' w') (busy : ∃ z, 1 < w z)
    {x : X} {z : Z} (hxz : d' x ≤ s' z) (hx : w z < r x) :
    ∃ n₀, ∀ n ≥ n₀, Visible X Z w w' n := by
  obtain ⟨z₀,h₀⟩ := busy
  obtain ⟨j,_,hj⟩ := univ.exists_max_image w ⟨z₀,mem_univ _⟩
  have hm (t) := hj t (mem_univ _)
  have hp := h₀.trans_le (hm z₀)
  obtain ⟨i,hij,hi⟩ := h.incoming j (by linarith)
  obtain ⟨t,ht,htx⟩ := h.minimum x
  have hs : w z < w j := hx.trans_le (htx ▸ hm t)
  have hz : (0 : ℚ) < Fintype.card Z := by
    have : Nonempty Z := ⟨z⟩
    exact_mod_cast Fintype.card_pos (α := Z)
  have ha : (Fintype.card X : ℚ)/Fintype.card Z < w j := by
    rw [div_lt_iff₀ hz,mul_comm]
    exact h.above_mean hm hs
  obtain ⟨n₀,hn⟩ := integer_padding (h.nonneg _) hx hp (by positivity) ha
  refine ⟨n₀+1,?_⟩
  rintro (_|n) hle
  · omega
  obtain ⟨k,hk,hb,ha⟩ := hn n (by omega)
  have hk' : 0 < k := by
    have := (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hz.le) _).trans_lt hk
    exact_mod_cast this
  refine ⟨k,hk',?_,h.pad he h' hxz hij hi _ (Nat.cast_nonneg k) ha hb⟩
  rw [div_pow,div_lt_iff₀ (by positivity),mul_comm] at hk
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin]
  exact_mod_cast hk.le

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
