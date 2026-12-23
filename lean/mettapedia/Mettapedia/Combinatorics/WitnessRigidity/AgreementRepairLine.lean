import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairBound

/-!
# Two readings can force complete deletion at total discrepancy one over the population size
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical

namespace Line

variable {m : ℕ}

def first (i : Fin 2) (x : Fin m) : ℕ := x.val + i.val
def second (_ : Fin 2) (x : Fin m) : ℕ := x.val

theorem impossible {p q : Fin m → ℝ} (hp : Law p) (hq : Law q) :
    ¬ Exact (Z := fun _ => ℕ) first second p q := by
  intro h
  have hh (i : Fin 2) := equal_mean hp.nn hq.nn (h i) (fun n => (n:ℝ))
  have hz := hh 0
  have ho := hh 1
  simp [mean,first,second,mul_add,sum_add_distrib,hp.total] at hz ho
  linarith

theorem blocked (p q : Fin m → ℝ) : Blocked (Z := fun _ => ℕ) first second p q :=
  fun _ _ hp hq _ _ => impossible hp hq

def pop (m : ℕ) := uniform (labels (id : Fin m → Fin m))

theorem law (hm : 0 < m) : Law (pop m) := label_law Function.injective_id hm

theorem step (hm : 0 < m) :
    (m:ℝ) * value (pop m) (pop m) (miss (first 1) (second 1)) ≤ 1 := by
  have hh := pair_list (Function.injective_id (α := Fin m))
    (Function.injective_id.comp (finRotate m).injective) hm (miss (first 1) (second 1))
  rw [relabel] at hh
  apply hh.trans
  cases m with
  | zero => omega
  | succ k =>
    rw [sum_eq_single (Fin.last k)]
    · exact (unit_miss _ _ _ _).2
    · rintro ⟨i,hi⟩ _ h
      have hh' : i < k := by
        have hn : i ≠ k := fun he => h (Fin.ext he)
        omega
      simp [first,second,miss,finRotate_of_lt hh']
    · simp

theorem sharp (hm : 0 < m) {C : ℝ} :
    Repair (Z := fun _ => ℕ) (first (m := m)) (second (m := m)) C ↔ (m:ℝ) ≤ C := by
  have ha := law hm
  have hb : (m:ℝ) * loss (Z := fun _ => ℕ) first second (pop m) (pop m) ≤ 1 := by
    have hz : value (pop m) (pop m) (miss (first 0) (second 0)) = 0 :=
      (value_zero ha ha).mpr (fun t => by rfl)
    rw [loss,Fin.sum_univ_two,hz,zero_add]
    exact step hm
  rw [criterion]
  constructor
  · intro h
    have hh := h _ _ ha ha (blocked _ _)
    exact le_of_mul_le_mul_right (hb.trans hh) ((blocked _ _).positive ha ha)
  intro h p q hp hq hh
  have he := (criterion _).mp (two (T := fun _ => ℕ) first second) _ _ hp hq hh
  simp only [Fintype.card_fin,min_self] at he
  exact he.trans (mul_le_mul_of_nonneg_right h (loss_nn hp hq _ _))

end Line

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
