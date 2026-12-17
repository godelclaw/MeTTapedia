import FourToSix

/-!
# Signed faces under strict separation

A threshold that genuinely separates the two parity classes retains
strict signs after taking any coordinate difference. Multiplicities
and arbitrary rational weights on the faces are allowed.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

abbrev Point (n : ℕ) := Fin n → Bool
def sign (x : Bool) : ℚ := if x then 1 else -1
def parity {n} (x : Point n) := ∏ j, sign (x j)
def unit {n} (z : Words n) := ∀ j, z j = 1
def value {n} (z : Words n) (x : Point n) := face z (sign ∘ x)
def corner {n} (x : Point n) : Words n := fun i => if x i then 2 else 0
def readAt {n} (z : Words n) : Point n := fun i => decide (z i = 2)
def parityOf {n} (z : Words n) := ∏ i, Incidence.slope (z i)

variable {n : ℕ} {z : Words n} {x : Point n}

theorem corner_sign (x : Point n) (i : Fin n) :
    Incidence.slope (corner x i) = sign (x i) := by
  cases h : x i <;> norm_num [corner,h,sign,Incidence.slope]

theorem corner_dense (x : Point n) : dense (corner x) := by
  intro i
  cases h : x i <;> simp [corner,h]

theorem corner_read (d : dense z) : corner (readAt z) = z := by
  funext i
  have h := d i
  unfold corner readAt
  generalize z i = u at *
  fin_cases u <;> first | contradiction | decide

theorem point_sign (z : Words n) (hz : dense z) (i : Fin n) :
    sign (readAt z i) = Incidence.slope (z i) := by
  simpa only [corner_read hz] using (corner_sign (readAt z) i).symm

theorem read_corner (x : Point n) : readAt (corner x) = x := by
  funext i
  unfold readAt corner
  generalize x i = u
  cases u <;> decide

theorem parity_read (d : dense z) : parity (readAt z) = parityOf z := by
  exact prod_congr rfl fun j _ => point_sign z d j

theorem parity_sq (x : Point n) : parity x * parity x = 1 := by
  rw [parity,← prod_mul_distrib]
  exact prod_eq_one fun j _ => by cases h : x j <;> norm_num [sign]

theorem parity_cases (x : Point n) : parity x = 1 ∨ parity x = -1 := signed (parity_sq x)

theorem val_unit (h : unit z) (x : Point n) : value z x = 1 := by
  unfold value face
  apply prod_eq_one
  intro j _
  simp [h j,Incidence.slope]

theorem clash_zero (w : Words n) (x : Point n) (i : Fin n)
    (u : w i ≠ 1) (v : w i ≠ corner x i) : value w x = 0 := by
  unfold value face
  apply prod_eq_zero (mem_univ i)
  rw [Function.comp_apply,← corner_sign x i,
    signs_ne (corner x i) (w i) (corner_dense x i) u (Ne.symm v),
    neg_mul,sq _ (corner_dense x i),add_neg_cancel]

theorem val_dense (d : dense z) (x : Point n) :
    value z x = if z = corner x then (2 : ℚ)^n else 0 := by
  by_cases e : z = corner x
  · subst z
    simp only [↓reduceIte,value,face,Function.comp_apply,corner_sign]
    have h (j : Fin n) : 1 + sign (x j) * sign (x j) = 2 := by
      cases h : x j <;> norm_num [sign]
    simp [h]
  obtain ⟨i,p⟩ := Function.ne_iff.mp e
  simp only [e,↓reduceIte,clash_zero z x i (d i) p]

theorem val_nonneg (w : Words n) (x : Point n) : 0 ≤ value w x := by
  unfold value face
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj]
    apply mul_nonneg _ ih
    rw [Function.comp_apply]
    generalize w j = u
    cases t : x j <;> fin_cases u <;> norm_num [sign,Incidence.slope]

def plug (i : Fin (n+1)) (v : Bool) (x : Point n) : Point (n+1) :=
  Fin.insertNth (α := fun _ => Bool) i v x

theorem parity_plug (i : Fin (n+1)) (v : Bool) (x : Point n) :
    parity (plug i v x) = sign v * parity x := by
  rw [parity, Fin.prod_univ_succAbove _ i]
  simp [plug,parity]

theorem val_plug (z : Words (n+1)) (i : Fin (n+1)) (v : Bool) (x : Point n) :
    value z (plug i v x) =
      (1 + Incidence.slope (z i) * sign v) * value (eraseSite i z) x := by
  rw [value,face,Fin.prod_univ_succAbove _ i]
  simp [value,face,plug,eraseSite]

variable {α : Type*}

def eval (T : Finset α) (w : α → Words n) (a : α → ℚ) (x : Point n) :=
  ∑ t ∈ T, a t * value (w t) x

def strict (T : Finset α) (w : α → Words n) (a : α → ℚ) :=
  ∀ x, 0 < parity x * eval T w a x

def rising (T : Finset α) (w : α → Words (n+1)) (a : α → ℚ) :=
  ∀ (i : Fin (n+1)) (x : Point n), 0 < parity x *
    (eval T w a (plug i true x) - eval T w a (plug i false x))

abbrev active (T : Finset α) (w : α → Words n) (i : Fin n) :=
  T.filter fun t => w t i ≠ 1

variable {T : Finset α} {w : α → Words (n+1)} {a : α → ℚ}

theorem strict.rise (h : strict T w a) : rising T w a := by
  intro i x
  have p := h (plug i true x)
  have q := h (plug i false x)
  rw [parity_plug,show sign true = 1 by rfl,one_mul] at p
  rw [parity_plug,show sign false = -1 by rfl,neg_one_mul,neg_mul] at q
  rw [mul_sub]
  linarith

theorem derivative (T : Finset α) (w : α → Words (n+1)) (a : α → ℚ)
    (i : Fin (n+1)) (x : Point n) :
    eval T w a (plug i true x) - eval T w a (plug i false x) =
      2 * eval (active T w i) (eraseSite i ∘ w) (fun t => a t * Incidence.slope (w t i)) x := by
  rw [eval,eval,← sum_sub_distrib,eval,active,sum_filter,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [val_plug,val_plug]
  by_cases e : w t i = 1
  · simp [e,Incidence.slope]
  simp only [e,ne_eq,not_false_eq_true,↓reduceIte,Function.comp_apply,
    show sign true = 1 by rfl, show sign false = -1 by rfl]
  ring

theorem rising.step (h : rising T w a) (i : Fin (n+1)) :
    strict (active T w i) (eraseSite i ∘ w) (fun t => a t * Incidence.slope (w t i)) := by
  intro x
  have p := h i x
  rw [derivative] at p
  linarith

end SignedFaces.Cube
