import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicClass

/-!
# A linear reading supported on a single radial column
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I]

theorem single (p : Test d L B) (s : signs c) (z : D L B c i = 0) :
    ∃ f : Form Y, VSpace L B c ≤ f.ker ∧ f (A L B c i) = 1 ∧
      ∀ k, k ≠ i → f (A L B c k) = 0 := by
  obtain ⟨u,T,ind,r,h⟩ := rigidity d L B p.sep c s (p.cap c s)
  let J := (jacobian L B c).rangeRestrict
  let a := Ternary.radial J c
  let b := vertical J
  have v : b i = 0 := Subtype.ext z
  have t : u i = true := by
    cases e : u i
    · exact (ind.ne_zero i (by simp only [select,e];exact v)).elim
    rfl
  have none (l) : entry T i l = 0 := by
    by_contra m
    have e := r.value h (h.swap m)
    have q : select u b a i = 0 := by simp [select,t,v]
    exact (smul_ne_zero (neg_ne_zero.mpr (h.swap m)) (ind.ne_zero l)) (e.symm.trans q)
  obtain ⟨f,g⟩ := pick ind i
  have get (k) : f (select u a b k : (jacobian L B c).range) = unit k i := g k
  have alt (k) : f (select u b a k : (jacobian L B c).range) = 0 := by
    have q := congrArg (fun w : (jacobian L B c).range => f w) (r.column k)
    simp only [Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      map_add,map_sum,map_smul,Submodule.coe_zero,map_zero] at q
    suffices (∑ l, entry T l k * f (select u a b l : (jacobian L B c).range)) = 0 by
      exact (zero_add _).symm.trans ((congrArg (· + f (select u b a k : (jacobian L B c).range)) this.symm).trans q)
    apply sum_eq_zero
    intro l _
    rw [get]
    by_cases w : l = i
    · rw [w,none,zero_mul]
    simp [unit,Ne.symm w]
  have first := get i
  simp only [select,t,↓reduceIte] at first
  refine ⟨f,Submodule.span_le.mpr ?_,first.trans (by simp [unit]),?_⟩
  · rintro _ ⟨k,rfl⟩
    change f (b k) = 0
    cases e : u k
    · have n : i ≠ k := fun a => by subst k; simp [t] at e
      simpa [select,e,unit,n] using get k
    simpa [select,e] using alt k
  intro k n
  change f (a k) = 0
  cases e : u k
  · simpa [select,e] using alt k
  simpa [select,e,unit,n.symm] using get k

end Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
