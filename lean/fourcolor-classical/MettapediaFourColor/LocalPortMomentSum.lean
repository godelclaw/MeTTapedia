import MettapediaFourColor.LocalPortMoment
import MettapediaFourColor.LocalPortEnter

/-!
# Linear combinations of four-position cancellations

Each test is summed over the three nonzero differences. The resulting
weight is independent of the names of the four colours. Coefficients
may have either sign. Cancellation takes place inside each closed set
of actual exterior colourings.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {w : Word k}

abbrev Law (k : ℕ) := List (ℤ × Probe k)

def pay (d : Probe k) (w : Word k) : ℤ :=
  value d (0,1) w + value d (1,0) w + value d (1,1) w

def weight (w : Word k) : Law k → ℤ
  | [] => 0
  | (n,d) :: l => n * pay d w + weight w l

abbrev Valid (l : Law k) := ∀ t ∈ l, t.2.Valid

structure Closed (H : SimpleGraph W) (S : Finset (W → Ink)) : Prop where
  good : ∀ p ∈ S, Vertex.Proper H p
  step : ∀ p ∈ S, ∀ q, Vertex.Step H p q → q ∈ S

variable {S : Finset (W → Ink)} {l : Law k}

theorem sum_zero (disk : Divides H z) (v : Valid l) (cl : Closed H S) :
    ∑ p ∈ S, weight (p ∘ z) l = 0 := by
  induction l with
  | nil => simp [weight]
  | cons t l ih =>
    obtain ⟨n,d⟩ := t
    have vd : d.Valid := v (n,d) List.mem_cons_self
    have vl : Valid l := fun t h => v t (List.mem_cons_of_mem _ h)
    have c := fun (a : Ink) (nz : a ≠ 0) => cancel disk vd nz S cl.good cl.step
    simp only [weight,pay,Finset.sum_add_distrib,← Finset.mul_sum,ih vl,
      c (0,1) (by decide +kernel),c (1,0) (by decide +kernel),c (1,1) (by decide +kernel),
      add_zero,mul_zero]

def fix (x y t : Ink) := Crown.name (y+x+(0,1)) (t+x)
def shift (x y a : Ink) := fix x y a + fix x y 0

theorem fix_inj (x y : Ink) : Function.Injective (fix x y) :=
  fun {_ _} => (show ∀ x y i j : Ink, fix x y i = fix x y j → i = j by decide +kernel) x y _ _

theorem fix_surj (x y : Ink) : Function.Surjective (fix x y) :=
  Finite.surjective_of_injective (fix_inj x y)

theorem fix_first (x y : Ink) : fix x y x = 0 :=
  (show ∀ x y : Ink, fix x y x = 0 by decide +kernel) _ _

theorem fix_next {x y : Ink} (ne : x ≠ y) : fix x y y = (0,1) :=
  (show ∀ x y : Ink, x ≠ y → fix x y y = (0,1) by decide +kernel) _ _ ne

private theorem fixed_bit (x y b i j : Ink) (nz : b ≠ 0) :
    bit (shift x y b) (fix x y i) = bit (shift x y b) (fix x y j) ↔
      bit b i = bit b j := by
  revert x y b i j
  decide +kernel

theorem fixed_value (x y : Ink) (d : Probe k) (b : Ink) (nz : b ≠ 0) :
    value d (shift x y b) (fix x y ∘ w) = value d b w := by
  have eq : layer (shift x y b) (fix x y ∘ w) = layer b w := by
    funext i
    simp only [layer,Function.comp_apply,fixed_bit _ _ _ _ _ nz]
  simp only [value,eq,sign,Function.comp_apply,(fix_inj x y).eq_iff]

theorem fixed_pay (x y : Ink) (d : Probe k) : pay d (fix x y ∘ w) = pay d w := by
  have three (f : Ink → ℤ) :
      f (0,1) + f (1,0) + f (1,1) =
        f (shift x y (0,1)) + f (shift x y (1,0)) + f (shift x y (1,1)) := by
    have e : [shift x y (0,1),shift x y (1,0),shift x y (1,1)].Perm
        [(0,1),(1,0),(1,1)] := by
      revert x y
      decide +kernel
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using
      (e.map f).sum_eq.symm
  unfold pay
  rw [three (fun b => value d b (fix x y ∘ w))]
  simp only [fixed_value _ _ _ (0,1) (by decide +kernel),
    fixed_value _ _ _ (1,0) (by decide +kernel),fixed_value _ _ _ (1,1) (by decide +kernel)]

theorem fixed_weight (x y : Ink) : weight (fix x y ∘ w) l = weight w l := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [weight,fixed_pay,ih]

end
end FourColor.Augment.Local.Port.Dual.Moment
