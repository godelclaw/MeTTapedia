import Mettapedia.Combinatorics.WitnessRigidity.SortedBudgetCommon

/-!
# Obstructions from just one uncrossing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
open Finset JointTest LinearBudget
open scoped Classical

variable {I : Type*}
noncomputable section

universe u
variable {X Y : Type u} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ}
variable {f : X × Y → ℝ} {T : X × Y → Prop}
variable [LinearOrder X] [LinearOrder Y]

omit [Fintype X] [Fintype Y] in
theorem Fits.exchange (h : Fits Chain f) {x u : X} {y v : Y}
    (hc : (x,y) ≤ (u,v) ∨ (u,v) ≤ (x,y))
    (hs : f (x,v) + f (u,y) ≤ 0) : f (x,y) + f (u,v) ≤ 0 := by
  let T (z : X × Y) := z = (x,y) ∨ z = (u,v)
  have ht : Chain T := by
    rintro a (rfl|rfl) b (rfl|rfl)
    · exact .inl le_rfl
    · exact hc
    · exact hc.symm
    · exact .inl le_rfl
  obtain ⟨l,a,b,hl,ha,hb⟩ := h T ht
  have he := mul_nonpos_of_nonneg_of_nonpos hl hs
  linarith [ha x v,ha u y,hb x y (.inl rfl),hb u v (.inr rfl)]

def Both (f : X × Y → ℝ) := Fits Chain f ∧ Fits Chain (-f)

omit [Fintype X] [Fintype Y] in
theorem Both.exchange (h : Both f) {x u : X} {y v : Y}
    (hc : (x,y) ≤ (u,v) ∨ (u,v) ≤ (x,y))
    (hs : f (x,v) + f (u,y) = 0) : f (x,y) + f (u,v) = 0 := by
  have he := h.2.exchange hc (by simp only [Pi.neg_apply]; linarith)
  simp only [Pi.neg_apply] at he
  exact le_antisymm (h.1.exchange hc hs.le) (by linarith)

omit [Fintype X] [Fintype Y] in
theorem Fits.loose (h : ∀ z, f z ≤ 0) : Fits Chain f :=
  fun _ _ => ⟨0,fun _ => 0,fun _ => 0,le_rfl,by simp,fun x y _ => by simpa using h (x,y)⟩

omit [Fintype X] [Fintype Y] in
theorem Fits.additive (a : X → ℝ) (b : Y → ℝ) (h : ∀ x y, f (x,y) = a x + b y) :
    Fits Chain f :=
  fun _ _ => ⟨1,a,b,zero_le_one,fun x y => by rw [one_mul,h],fun x y _ => (h x y).le⟩

omit [Fintype X] [Fintype Y] in
theorem Both.additive (a : X → ℝ) (b : Y → ℝ) (h : ∀ x y, f (x,y) = a x + b y) :
    Both f :=
  ⟨Fits.additive a b h,Fits.additive (-a) (-b) (fun x y => by simp [h,add_comm])⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
