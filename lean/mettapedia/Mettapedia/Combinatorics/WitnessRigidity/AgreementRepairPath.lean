import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairCommon
import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairLine

/-!
# An alternating path of length twice the sharp repair constant
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical

namespace Path

variable {m : ℕ}

def observe (i : Fin 2) (z : Fin m × Bool) := if z.2 then z.1.val + i.val else z.1.val

def side (m : ℕ) (b : Bool) (x : Fin m) := (x,b)

def group (m : ℕ) (b : Bool) := uniform (labels (side m b))

theorem injective (m : ℕ) (b : Bool) : Function.Injective (side m b) :=
  fun _ _ h => congrArg Prod.fst h

theorem law (hm : 0 < m) (b : Bool) : Law (group m b) := label_law (injective m b) hm

theorem fixed {p : Fin m × Bool → ℝ} {b : Bool} (h : Uses (group m b) p)
    (z : Fin m × Bool) (hz : p z ≠ 0) : z.2 = b := by
  by_contra hn
  have hh : z ∉ labels (side m b) := by
    intro he
    obtain ⟨i,rfl⟩ := Commitment.member he
    exact hn rfl
  exact hz (h z (by simp [group,uniform,mark,hh]))

theorem step {p : Fin m × Bool → ℝ} {b : Bool} (hp : Law p) (h : Uses (group m b) p) :
    mean p ((fun n : ℕ => (n:ℝ)) ∘ observe 1) =
      mean p ((fun n : ℕ => (n:ℝ)) ∘ observe 0) + (if b then 1 else 0) := by
  let c : ℝ := if b then 1 else 0
  have he : c = ∑ z, p z * c := by rw [← sum_mul,hp.total,one_mul]
  change _ = _ + c
  rw [he,mean,mean,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : p z = 0
  · simp [hz]
  have hb := fixed h z hz
  cases b <;> simp [observe,hb,c,mul_add]

theorem blocked (m : ℕ) : Blocked (Z := fun _ => ℕ) observe observe (group m true) (group m false) := by
  intro p q hp hq hu hv he
  have h (i : Fin 2) := equal_mean hp.nn hq.nn (he i) (fun n => (n:ℝ))
  have hl := step hp hu
  have hr := step hq hv
  simp only [h,ite_true,Bool.false_eq_true,ite_false] at hl hr
  linarith

end Path

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
