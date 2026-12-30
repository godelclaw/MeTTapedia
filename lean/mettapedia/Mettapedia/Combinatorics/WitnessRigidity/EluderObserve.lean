import Mettapedia.Combinatorics.WitnessRigidity.Contrast
import Mettapedia.Combinatorics.WitnessRigidity.EluderBudget

/-!
# From observable distinctions to certificates shared among adaptive paths
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Eluder
open Finset
open scoped Classical

noncomputable section

variable {X Q : Type*} {R : X → Q → Prop} {P U V : X → Prop}
variable {S T : Finset Q} {x z : X} {q : Q} {m n d c : ℕ}

def answers (R : X → Q → Prop) (x : X) (q : Q) : Bool := decide (R x q)

@[simp] theorem answers_eq : answers R x q = answers R z q ↔ (R x q ↔ R z q) := by
  by_cases hx : R x q <;> by_cases hz : R z q <;> simp [answers,hx,hz]

/-- Compare positive replies to each other for routing and to forbidden
replies for soundness. Comparisons among forbidden replies are unnecessary. -/
def differences (P U : X → Prop) (R : X → Q → Prop) (w : Q → Bool) :=
  ∃ x z, P x ∧ (P z ∨ ¬U z) ∧ w = mask (answers R x) (answers R z)

def cost (P U : X → Prop) (R : X → Q → Prop) (c : ℕ) (S : Finset Q) :=
  c * (Contrast.core P U R S).card + (rank (differences P U R) S - 1)

theorem needed_le (P U : X → Prop) (R : X → Q → Prop) (S : Finset Q) :
    (Contrast.core P U R S).card ≤ rank (differences P U R) S := by
  obtain ⟨hs,_,hp,_⟩ := Contrast.spec P U R S
  apply private_le hs
  intro i hi
  obtain ⟨x,z,hx,hz,he,h⟩ := Contrast.private_iff.mp hp i hi
  exact ⟨_,⟨x,z,hx,Or.inr hz,rfl⟩,fun hn => he (answers_eq.mp (mask_off.mp hn)),
    fun j hj hji => mask_off.mpr (answers_eq.mpr (h j hj hji))⟩

theorem cost_bound (hr : rank (differences P U R) S ≤ m) :
    cost P U R c S ≤ c*m + (m-1) :=
  Nat.add_le_add (Nat.mul_le_mul_left _ ((needed_le _ _ _ _).trans hr))
    (Nat.sub_le_sub_right hr _)

theorem Below.keeps (h : Below (differences P U R) S T) :
    Contrast.keeps P U R S T := by
  apply Contrast.keeps_iff.mpr
  intro x z hx hz he i hi
  have hh : differences P U R (mask (answers R x) (answers R z)) :=
    ⟨x,z,hx,Or.inr hz,rfl⟩
  exact answers_eq.mp (mask_off.mp
    (h _ hh (fun j hj => mask_off.mpr (answers_eq.mpr (he j hj))) i hi))

variable [DecidableEq Q] {t : QueryTree Q Bool Bool d}

theorem certify (ht : ∀ z, t.run (answers R z) = true → U z)
    (hx : P x) (hy : t.run (answers R x) = true)
    (hc : Contrast.keeps P U R (t.trace (answers R x)) T) :
    ∀ z, (∀ q ∈ T, R x q ↔ R z q) → U z := by
  intro z he
  by_contra hn
  have hh := Contrast.keeps_iff.mp hc _ _ hx hn he
  exact hn (ht z ((t.indistinguishable (g := answers R z)
    (fun q hq => answers_eq.mpr (hh q hq))).symm.trans hy))

/-- The selected positive class can be any subset of the promised class.
The budget applies only to its realized transcripts. -/
theorem certificates [Fintype X] (t : QueryTree Q Bool Bool d)
    (ht : ∀ z, t.run (answers R z) = true → U z)
    (hp : ∀ x, V x → P x)
    (hv : ∀ x, V x → t.run (answers R x) = true)
    (hc : ∀ x, V x → cost P U R c (t.trace (answers R x)) ≤ n) :
    ∃ B : Finset (Q → Bool),
      (∀ x, V x → ∃ y ∈ B, ∀ z, (∀ q ∈ Contrast.core P U R (t.trace y),
        R x q ↔ R z q) → U z) ∧
      ∑ y ∈ B, 2^(c * (Contrast.core P U R (t.trace y)).card) ≤ 2^n := by
  let E := (univ.filter V).image (answers R)
  have he (y) (hy : y ∈ E) : ∃ x, V x ∧ answers R x = y := by simpa [E] using hy
  have hh (u) (hu : u ∈ E) (v) (hv : v ∈ E) : differences P U R (mask u v) := by
    obtain ⟨x,hx,rfl⟩ := he _ hu
    obtain ⟨z,hz,rfl⟩ := he _ hv
    exact ⟨x,z,hp x hx,Or.inl (hp z hz),rfl⟩
  have hb (y) (hy : y ∈ E) : cost P U R c (t.trace y) ≤ n := by
    obtain ⟨x,hx,rfl⟩ := he _ hy
    exact hc x hx
  obtain ⟨B,_,hu,hb⟩ := pool _ t hh (fun y => c*(Contrast.core P U R (t.trace y)).card) hb
  refine ⟨B,?_,hb⟩
  intro x hx
  obtain ⟨y,hy,hd⟩ := hu (answers R x) (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩))
  exact ⟨y,hy,certify ht (hp x hx) (hv x hx)
    (Priced.Covers.trans hd.keeps (Contrast.spec _ _ _ _).2.1)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Eluder
