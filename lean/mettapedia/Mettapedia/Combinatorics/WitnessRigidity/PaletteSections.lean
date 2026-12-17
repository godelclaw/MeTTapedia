import Mettapedia.Combinatorics.WitnessRigidity.PaletteActive

/-!
# Two affine sections with disjoint output values
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I : Type*} {i : I} {v : Input I} {q : Input I → F}

abbrev Rest (i : I) := { j : I // j ≠ i }

section
variable [DecidableEq I]

def put (i : I) (x : Vec (Rest i)) (j : I) := if h : j = i then 0 else x ⟨j,h⟩

def insertZero (i : I) : Input (Rest i) →ₗ[F] Input I where
  toFun p := (put i p.1,put i p.2)
  map_add' x y := by ext j <;> by_cases k : j = i <;> simp [put,k]
  map_smul' t p := by ext j <;> by_cases k : j = i <;> simp [put,k]

theorem insert_valid (s : OnSite i v) (p : Input (Rest i)) (t : F) :
    insertZero i p + t • v ∈ legal I ↔ p ∈ legal (Rest i) := by
  constructor
  · intro h j k
    simpa [insertZero,put,j.2,(s.2 j j.2).2] using
      h j (by simp [insertZero,put,j.2,(s.2 j j.2).1,k])
  intro g
  apply site_line s _ (by simp [insertZero,put])
  intro j u
  by_cases a : j = i
  · simp [insertZero,put,a]
  simpa [insertZero,put,a] using g ⟨j,a⟩ (by simpa [insertZero,put,a] using u)

def sectionAt (q : Input I → F) (i : I) (v : Input I) (t : F) (p : Input (Rest i)) :=
  center q v (insertZero i p) + t • v

theorem section_valid (s : OnSite i v) (p : Input (Rest i)) (t : F) :
    sectionAt q i v t p ∈ legal I ↔ p ∈ legal (Rest i) := by
  rw [sectionAt,center,add_assoc,← add_smul,insert_valid s]

theorem section_affine (h : Quadratic q) (i : I) (v : Input I) (t : F)
    (p r : Input (Rest i)) :
    sectionAt q i v t (p+r) = sectionAt q i v t p + sectionAt q i v t r - sectionAt q i v t 0 := by
  simp only [sectionAt,center,map_add,map_zero,tilt_sum h,mul_sub,mul_add,add_smul,sub_smul]
  abel

theorem section_value (h : Quadratic q) {c : F}
    (b : ∀ p ∈ legal I, q p ≠ c) (s : OnSite i v) (a : sq q v ≠ 0)
    {p : Input (Rest i)} (u : p ∈ legal (Rest i)) (t : F) :
    q (sectionAt q i v t p) = (c + sq q v) + t^2 * sq q v := by
  have e (k : F) : q (sectionAt q i v k p) =
      q (center q v (insertZero i p)) + k^2 * sq q v := by
    rw [sectionAt,tilt_line h,centered h a,mul_zero,add_zero]
  have r (k : F) := b _ ((section_valid (q := q) s p k).mpr u)
  simp_rw [e] at r
  have f : ∀ x y c : F, y ≠ 0 → (∀ k : F, x + k^2*y ≠ c) → x = c+y := by decide
  rw [e,f _ _ _ a r]

end

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
