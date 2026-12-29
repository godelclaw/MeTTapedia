import Mettapedia.Combinatorics.WitnessRigidity.PackingTensor

/-!
# Adding and scaling orthogonal representations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PackingBound
open Finset
open scoped Classical BigOperators

noncomputable section

variable {F G T Y J : Type*} [Fintype F] [Fintype G] [Fintype Y] [Fintype J]
variable {w : F → ℚ} {h : F → ℚ} {v : T → F → ℚ}
variable {R : T → T → Prop} {u : T → ℚ}

variable {r s : ℚ} {u' : T → ℚ}

theorem Covers.mono (b : Covers R u r) (hu : ∀ t, u' t ≤ u t) : Covers R u' r := by
  obtain ⟨F,fi,w,h,v,hf,hb,hh⟩ := b
  exact ⟨F,fi,w,h,v,hf,fun t => (hu t).trans (hb t),hh⟩

theorem dot_scale (a b : F → ℚ) (d : ℚ) :
    dot (fun i => d * w i) a b = d * dot w a b := by
  simp [dot,mul_sum,mul_assoc]

theorem Covers.scale (b : Covers R u r) (hd : 0 ≤ s) :
    Covers R (fun t => s*u t) (s*r) := by
  obtain ⟨F,fi,w,h,v,hf,hb,rfl⟩ := b
  refine ⟨F,fi,fun i => s * w i,h,v,⟨fun i => mul_nonneg hd (hf.positive i),?_,?_⟩,?_,dot_scale _ _ _⟩
  · intro t
    rw [dot_scale,dot_scale]
    exact mul_le_mul_of_nonneg_left (hf.norm t) hd
  · intro a b hab
    rw [dot_scale,hf.orthogonal _ _ hab,mul_zero]
  intro t
  rw [dot_scale]
  exact mul_le_mul_of_nonneg_left (hb t) hd

theorem dot_join (w a b : F → ℚ) (w' a' b' : G → ℚ) :
    dot (Sum.elim w w') (Sum.elim a a') (Sum.elim b b') =
      dot w a b + dot w' a' b' := by
  simp [dot,Fintype.sum_sum_type]

theorem Covers.add (b : Covers R u r) (c : Covers R u' s) :
    Covers R (fun t => u t + u' t) (r+s) := by
  obtain ⟨F,fi,w,h,v,hf,hb,rfl⟩ := b
  obtain ⟨G,gi,w',h',v',hf',hb',rfl⟩ := c
  refine ⟨F ⊕ G,inferInstance,Sum.elim w w',Sum.elim h h',fun t => Sum.elim (v t) (v' t),
    ⟨?_,?_,?_⟩,?_,dot_join _ _ _ _ _ _⟩
  · rintro (i|i)
    · exact hf.positive i
    exact hf'.positive i
  · intro t
    rw [dot_join,dot_join]
    exact add_le_add (hf.norm t) (hf'.norm t)
  · intro a b e
    rw [dot_join,hf.orthogonal _ _ e,hf'.orthogonal _ _ e,add_zero]
  intro t
  rw [dot_join]
  exact add_le_add (hb t) (hb' t)

end

end Mettapedia.Combinatorics.WitnessRigidity.PackingBound
