import MettapediaFourColor.LocalPortMinorityTally
import MettapediaFourColor.LocalPortMinorityRigid

/-!
# When an indicator satisfies every alternating relation

Compare the number of cut positions seeing the selected layer on
the right with the number seeing it on the left. A change of origin
can reverse the sign of the sum but preserves the zero equation.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Board

variable {r : ℕ} {a : Ink} {N : Word (r + 1) → ℤ} {s : ℕ}

def Shows (N : Word (r + 1) → ℤ) (s : ℕ) :=
  ∀ x : Row r, N (row x) = (cost x s : ℤ)

def before (s : ℕ) (a : Ink) (j : Pos r) := layer a j &&& pull a j s
def beyond (s : ℕ) (a : Ink) (j : Pos r) := layer a (j+1) &&& pull a j s

def signed (r s : ℕ) :=
  directions.all fun a => balance r (beyond (r := r) s a) (before s a)

theorem product (h : Shows N s) (x : Row r) (nz : a ≠ 0) (i j : Pos r) :
    (cost x (layer a i &&& pull a j s) : ℤ) =
      Prism.layer a (row x) i * N (tail (row x) a j) := by
  classical
  rw [← cut_at,h,cost_eq,cost_eq,lit_and,lit_layer _ _ _ nz,lit_pull]
  by_cases hit : Lit (cut a j x) s
  · simp only [hit,and_true,↓reduceIte,Nat.cast_one,mul_one]
    exact (show ∀ u : F2, ((if u = 1 then 1 else 0 : ℕ) : ℤ) = Prism.height u
      by decide +kernel) _
  simp [hit]

theorem origin_sum (h : Shows N s) (check : signed r s = true)
    (x : Row r) (nz : a ≠ 0) : ∑ i, rise a (row x) i * N (tail (row x) a i) = 0 := by
  have ha := (show ∀ t : Ink, t ≠ 0 → t ∈ directions by decide +kernel) _ nz
  have eq := congrArg (Nat.cast (R := ℤ)) (balanced x (List.all_eq_true.mp check _ ha))
  simp only [Nat.cast_sum,before,beyond,product h x nz] at eq
  simp only [rise,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
  exact eq

theorem alternating_of_signed (h : Shows N s) (name : Anonymous N)
    (check : signed r s = true) : Alternates N := by
  intro a nz w i
  let v := tail w a i
  let c := v 0
  let e := Fifths.centre c
  have z : (e ∘ v) 0 = 0 :=
    (show ∀ t : Ink, t+t = 0 by decide +kernel) _
  obtain ⟨x,eq⟩ := cover z
  have bad := origin_sum h check x nz
  rw [eq] at bad
  let sign : ℤ := if bit a c = 0 then 1 else -1
  have ne : sign ≠ 0 := by unfold sign; split <;> decide
  have orient (j) : rise a (e ∘ v) j = sign * rise a v j :=
    (show ∀ t c u b : Ink, t ≠ 0 →
      Prism.height (bit t (u+c)) - Prism.height (bit t (b+c)) =
      (if bit t c = 0 then (1 : ℤ) else -1) *
        (Prism.height (bit t u) - Prism.height (bit t b))
      by decide +kernel) a c (v (j+1)) (v j) nz
  have read (j) : N (tail (e ∘ v) a j) = N (interval w a i j) := by
    have commute : tail (e ∘ v) a j = e ∘ tail v a j := by
      funext t
      simp only [tail,Function.comp_apply,e,Fifths.centre,Equiv.coe_fn_mk]
      split
      · exact add_right_comm _ _ _
      rfl
    rw [commute,name]
    exact congrArg N (tail_twice _ _ _ _)
  simp_rw [orient,read,mul_assoc,← Finset.mul_sum] at bad
  have done := (mul_eq_zero.mp bad).resolve_left ne
  simpa only [v,unchanged] using done

end Board

end
end FourColor.Augment.Local.Port.Dual.Minority
