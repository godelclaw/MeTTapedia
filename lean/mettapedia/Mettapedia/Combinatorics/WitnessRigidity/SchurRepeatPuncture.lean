import Mettapedia.Combinatorics.WitnessRigidity.SchurRepeatFiber

/-!
# Equality on a punctured set makes a zero-set mask available for every contraction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem Orth.mask_zero (hw : Orth w s A B) (ne : ∀ i ∈ s, w i ≠ 0)
    (e : s.card ≤ dim A s + dim B s) (hv : Orth v s A B) :
    Stable (part A s) (restrict s (mask (s.filter fun i => v i = 0))) := by
  have step := (hw.ratio ne e hv).fiber 0
  have eq : restrict s (mask (s.filter fun i => v i = 0)) =
      mask (level (restrict s (v/w)) 0) := by
    funext j
    change mask _ (j : I) = _
    have value : restrict s (v/w) j = v j / w j := rfl
    simp [mask,mem_level,value,j.property,div_eq_zero_iff,ne j j.property]
  rwa [eq]

theorem Orth.puncture (h : Orth w univ (A*H) U) (hx : x ∈ A) (z : x i = 0) :
    Orth (w*x) (Cell A i)ᶜ H U := by
  apply h.contract hx (subset_univ _)
  intro j _ n
  exact ((mem_cell.mp (not_not.mp (mt mem_compl.mpr n))).symm x hx).trans z

theorem Shortest.puncture (p : Shortest o w A B C D E)
    (h : Orth w univ (A*H) U) (inc : B*(C*(D*E)) ≤ H*U)
    (hi : i ≠ o) (big : 2 ≤ (Cell A i).card) :
    dim H (Cell A i)ᶜ + dim U (Cell A i)ᶜ < (Cell A i)ᶜ.card := by
  obtain ⟨f,hf,zf,nf⟩ := full_cut p.a.one i
  obtain ⟨g,hg,zg,yes,st,small⟩ := p.shape.fiber hi big
  by_contra! e
  have nz (j) (m : j ∈ (Cell A i)ᶜ) : (w*f) j ≠ 0 := mul_ne_zero (p.ne j) (nf j m)
  have stbl := (h.puncture hf zf).mask_zero nz e (h.puncture hg zg)
  have eq : (Cell A i)ᶜ.filter (fun j => (w*g) j = 0) =
      (Cell A i)ᶜ.filter (fun j => g j = 0) := by
    ext j
    simp [mul_eq_zero,p.ne j]
  rw [eq] at stbl
  have part (x) (hx : x ∈ A) (z : x i = 0) (y) (hy : y ∈ B*(C*(D*E))) :=
    orth_iff.mp ((h.puncture hx z).restrict_mask (filter_subset _ _) stbl) y (inc hy)
  exact p.no_small hi yes st small (fun j m => nz j (mem_filter.mp m).1) (part f hf zf)
    (fun x hx z => part x hx z 1
      (mul_one_mem p.b.one (mul_one_mem p.c.one (mul_one_mem p.d.one p.e.one))))

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
