import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicSingle

/-!
# Minimizing the support of a radial reading
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

omit [DecidableEq I] in
theorem reduce [Fintype I] (a : I → Y) (V : Submodule F Y) {y : Y} (n : y ∉ V) :
    ∃ f : Form Y, V ≤ f.ker ∧ f y ≠ 0 ∧
      ∀ g : Form Y, V ≤ g.ker → ∀ i, g (a i) = 1 → f (a i) ≠ 0 →
      (∀ k, f (a k) = 0 → g (a k) = 0) → g y ≠ 0 := by
  let S := fun f : Form Y => univ.filter (fun k => f (a k) ≠ 0)
  have ex : ∃ t : ℕ, ∃ f : Form Y, V ≤ f.ker ∧ f y ≠ 0 ∧ (S f).card = t := by
    obtain ⟨f,e,l⟩ := Submodule.exists_le_ker_of_notMem n
    exact ⟨_,f,l,e,rfl⟩
  obtain ⟨f,k,m,h⟩ := Nat.find_spec ex
  refine ⟨f,k,m,fun g l i o q z gy => ?_⟩
  let r := f - f (a i) • g
  have sm : S r ⊂ S f := by
    constructor
    · intro j w
      simp only [S,mem_filter,mem_univ,true_and] at w ⊢
      intro e
      exact w (by simp [r,e,z j e])
    intro u
    have t : i ∈ S r := u (by simp [S,q])
    simp [S,r,o] at t
  apply (Nat.find_min ex ((card_lt_card sm).trans_eq h))
  refine ⟨r,?_,by simp [r,gy,m],rfl⟩
  intro x hx
  change r x = 0
  simp [r,show f x = 0 from k hx,show g x = 0 from l hx]

variable [Fintype I]

theorem chart (r : Regular B) (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) :
    ∃ e α β, Chart d L B c i j e α β := by
  obtain ⟨e,n,o⟩ := l.rel
  obtain ⟨a,x,y,u,v⟩ := anchors p s l 1 0
  obtain ⟨b,z,w,m,t⟩ := anchors p s l 0 1
  have h := r.same p s l
  exact ⟨e,a,b,p,s,l,n,o,h,r.pair _ _ l.diff.symm h _ n,x,y,u,v,z,w,m,t⟩

theorem Chart.ker (h : Chart d L B c i j e α β) : VSpace L B c ≤ α.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  change α (D L B c k) = 0
  by_cases a : k = i
  · exact a.symm ▸ h.y
  by_cases b : k = j
  · rw [b,h.orient,map_smul,h.y,smul_zero]
  exact h.v k a b

end Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
