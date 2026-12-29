import Mettapedia.Combinatorics.WitnessRigidity.ServiceScaling

/-!
# Realizing canonical offer loads by a rational allocation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}

structure Allocation (d : X → Y) (s : Z → Y) (w : Z → ℚ) (P : X → Z → ℚ) : Prop where
  nonneg : ∀ x z, 0 ≤ P x z
  support : ∀ x z, 0 < P x z → d x ≤ s z
  row : ∀ x, ∑ z, P x z = 1
  column : ∀ z, ∑ x, P x z = w z

theorem Profile.allocation (h : Profile d s r w) :
    ∃ P, Allocation d s w P := by
  obtain ⟨q,c,hq,hc⟩ := scale h.nonneg
  obtain ⟨f,hf,ht⟩ := h.slots c hc
  have he : Fintype.card (X × Fin q) = Fintype.card (Σ z, Fin (c z)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hn : (Fintype.card X : ℚ)*q = ∑ z, (c z : ℚ) := by
      simp_rw [hc]
      rw [← sum_mul,h.total]
    exact_mod_cast hn
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,he⟩)
  let A (z : Z) (t : Σ z, Fin (c z)) : ℚ := if t.1 = z then 1 else 0
  let P (x : X) (z : Z) := (∑ i : Fin q, A z (e (x,i))) / q
  have hp : (0 : ℚ) < q := by exact_mod_cast hq
  refine ⟨P,?_,?_,?_,?_⟩
  · intro x z
    exact div_nonneg (sum_nonneg (fun _ _ => by unfold A;split <;> norm_num)) hp.le
  · intro x z hx
    by_contra hn
    have hu (i : Fin q) : (e (x,i)).1 ≠ z :=
      fun h => hn (h ▸ (show d x ≤ s (e (x,i)).1 from ht (x,i)))
    simp [P,A,hu] at hx
  · intro x
    unfold P
    rw [← Finset.sum_div,sum_comm]
    have hh (t) : ∑ z, A z t = 1 := by simp [A]
    simp only [hh,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one,div_self hp.ne']
  intro z
  unfold P
  rw [← Finset.sum_div,← Fintype.sum_prod_type (fun t => A z (e t)),Equiv.sum_comp e (A z),
    Fintype.sum_sigma,div_eq_iff hp.ne',← hc]
  rw [sum_eq_single z]
  · simp [A]
  · intro j _ hj
    simp [A,hj]
  simp

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
