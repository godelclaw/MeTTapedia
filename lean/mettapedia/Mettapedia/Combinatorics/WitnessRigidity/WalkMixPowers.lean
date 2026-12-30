import Mathlib.LinearAlgebra.Vandermonde
import Mettapedia.Combinatorics.WitnessRigidity.WalkMixMany

/-!
# An explicit list of columns with uniform recovery after arbitrary erasures
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {p d : ℕ} [Fact p.Prime]

def powers (d : ℕ) (a : ZMod p) (j : Fin d) : ZMod p := a ^ j.val

theorem basis (t : Fin d ↪ ZMod p) :
    Function.Bijective (synth (p := p) (fun i => powers d (t i))) := by
  apply Finite.injective_iff_bijective.mp
  intro x y he
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero t.injective
  intro j
  have hh := congrFun he j
  simp only [synth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,powers] at hh
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,hh,sub_self]

def width (p : ℕ) := p * steps p

abbrev Positions (p : ℕ) := ZMod p × Fin (width p)

def columns (d : ℕ) (y : Positions p) := powers d y.1

theorem length (p : ℕ) [NeZero p] :
    Fintype.card (Positions p) = p * width p := by
  rw [Fintype.card_prod,ZMod.card,Fintype.card_fin]

theorem wide (p : ℕ) [NeZero p] : 0 < width p := by
  have := NeZero.pos p
  unfold width steps
  positivity

theorem Near.adapt {A V : Type} {t s : Fintype A} {r q : Fintype V}
    {f : A → V} {n : ℕ} (h : @Near n A V t r f) : @Near n A V s q f := by
  obtain rfl := Subsingleton.elim t s
  obtain rfl := Subsingleton.elim r q
  exact h

omit [Fact p.Prime] in
theorem sites_in {Y : Type} (e : Fin d × Fin (steps p) ↪ Y) {U : Finset Y}
    (h : ∀ i, e i ∈ U) : sites e ⊆ U := by
  intro y hy
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  exact h z

theorem powers_mix (hd : d ≤ p) {U : Finset (Positions p)}
    (hu : (d+1) * width p ≤ U.card) :
    Near p (AddressMix.sumBits (columns d) U) := by
  have hk : steps p * Fintype.card (ZMod p) ≤ Fintype.card (Fin (width p)) := by
    rw [ZMod.card,Fintype.card_fin,width,mul_comm]
  have hj : 0 < Fintype.card (Fin (width p)) := by rw [Fintype.card_fin];exact wide p
  obtain ⟨t,e,he,hs⟩ := embed (U := U) (d := d) hk hj (by rwa [Fintype.card_fin])
  refine Near.adapt (result (e := e) (u := columns d) (U := U) (Fact.out : p.Prime).one_lt (by rwa [Fintype.card_fin]) ?_ ?_ (basis t))
  · intro i a
    rw [columns,he]
  exact sites_in e hs

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
