import Mathlib.Logic.Equiv.Fin.Rotate
import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportThreshold

/-!
# Two partitions arranged in an alternating cycle

A full saving forces every corner to occur. Its two alternating signs
give the only way to hide a signed discrepancy from both readings.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


open ObservationLaw

theorem rotate_constant {n : ℕ} (a : Fin n → ℝ)
    (h : ∀ i, a (finRotate n i) = a i) (x y : Fin n) : a x = a y := by
  let _ := x.neZero
  have he (k : ℕ) : a ((finRotate n)^[k] y) = a y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',h,ih]
  have hx := he (x-y).val
  rwa [← finCycle_eq_finRotate_iterate,finCycle_apply,add_sub_cancel] at hx

namespace Cycle

abbrev World (n : ℕ) := Fin n × Bool

variable {n : ℕ}

def fst (x : World n) := x.1

def snd (x : World n) := if x.2 then finRotate n x.1 else x.1

def price₁ : World n → World n → ℝ := miss fst fst
def price₂ : World n → World n → ℝ := miss snd snd

theorem mass_fst (p : World n → ℝ) (i : Fin n) :
    mass p fst i = p (i,true) + p (i,false) := by
  simp [mass,fst,Fintype.sum_prod_type,sum_add_distrib]
  rw [sum_eq_single i, sum_eq_single i] <;> simp_all

theorem mass_snd (p : World n → ℝ) (i : Fin n) :
    mass p snd (finRotate n i) = p (i,true) + p (finRotate n i,false) := by
  simp [mass,snd,Fintype.sum_prod_type,sum_add_distrib]

variable {p q : World n → ℝ}

theorem difference (hf : Equal p q fst fst) (hg : Equal p q snd snd) :
    (∀ i, p (i,true) - q (i,true) = q (i,false) - p (i,false)) ∧
    ∀ i j, p (i,true) - q (i,true) = p (j,true) - q (j,true) := by
  have hl (i : Fin n) : p (i,true) - q (i,true) = q (i,false) - p (i,false) := by
    have hh := hf i
    rw [mass_fst,mass_fst] at hh
    linarith
  refine ⟨hl,rotate_constant (fun i => p (i,true) - q (i,true)) ?_⟩
  intro i
  have hh := hg (finRotate n i)
  rw [mass_snd,mass_snd] at hh
  linarith [hl (finRotate n i)]

theorem full_support (hp : Law p) (hq : Law q) (h : penalty price₁ price₂ p q = 1) :
    n ≤ (live p).card ∧ n ≤ (live q).card := by
  obtain ⟨hf,hg,hd⟩ := (full_miss hp hq).mp h
  obtain ⟨hl,hr⟩ := difference hf hg
  have hpos : ∃ z, 0 < p z := by
    by_contra! h'
    have hh := sum_nonpos (s := univ) (fun z _ => h' z)
    exact one_pos.not_ge (hp.total ▸ hh)
  obtain ⟨⟨j,b⟩,hj⟩ := hpos
  have hqj := le_of_not_gt (fun h => hd (j,b) (j,b) hj h rfl rfl)
  have hc (w : World n → ℝ) (u : Bool) (hw : ∀ i, 0 < w (i,u)) : n ≤ (live w).card := by
    let f := fun i : Fin n => (i,u)
    have hsub : univ.image f ⊆ live w := image_subset_iff.mpr fun i _ =>
      mem_filter.mpr ⟨mem_univ _,hw i⟩
    have hi : Function.Injective f := fun i k he => congrArg Prod.fst he
    simpa [card_image_of_injective _ hi] using card_le_card hsub
  cases b
  · exact ⟨hc p false (fun i => by linarith [hl i,hl j,hr i j,hq.nn (i,false)]),
      hc q true (fun i => by linarith [hl j,hr i j,hp.nn (i,true)])⟩
  exact ⟨hc p true (fun i => by linarith [hr i j,hq.nn (i,true)]),
    hc q false (fun i => by linarith [hl i,hr i j,hp.nn (i,false)])⟩

end Cycle


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
