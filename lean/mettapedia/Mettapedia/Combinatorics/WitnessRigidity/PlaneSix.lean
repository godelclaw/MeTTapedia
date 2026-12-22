import Mettapedia.Combinatorics.WitnessRigidity.PlaneThird

/-!
# An informative slice for a plane with one square direction
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Plane
open Finset Module Peirce Mettapedia.Combinatorics.WitnessRigidity.Flag
open scoped Classical

variable {V Y : Type*} [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]
  {K T : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

theorem same {A : Finset V} {x : V} (t : Third K B)
    (i : ∀ d ∈ K, value B (x+d) ∈ A) : 2 ≤ #A := by
  obtain ⟨v,j,y,_,n⟩ := t
  have b : B v v ≠ 0 := by
    intro k
    exact n (by rw [k,map_zero,LinearMap.zero_apply])
  apply square (a := quad LinearMap.id B x) (v := shift LinearMap.id B x v) _ b
  intro r
  rw [← expand]
  exact i _ (K.smul_mem r j)

variable {e u : V}

theorem Axes.zero (a : Axes K B e u) {p : V →ₗ[F] F} (b : p e = 0)
    {v w : V} (i : v ∈ K) (j : w ∈ K) : p (B v w) = 0 := by
  obtain ⟨t,z⟩ := Submodule.mem_span_singleton.mp (a.one v i w j)
  rw [← z,map_smul,b,smul_zero]

theorem Axes.six (a : Axes K B e u) (h : ∀ a b, B a b = B b a)
    {A : Finset V} {x : V} (i : ∀ d ∈ K, value B (x+d) ∈ A)
    {p : V →ₗ[F] F} (b : p e = 0)
    (r : p (shift LinearMap.id B x u) = 1) : 6 ≤ #A := by
  let L := LinearMap.id (R := F) (M := V)
  let t := p (shift L B x e)
  let v := e - t • u
  have j := a.other
  have k : v ∈ K := K.sub_mem a.inside (K.smul_mem t j)
  have f : p (shift L B x v) = 0 := by
    have q : shift L B x v = shift L B x e - t • shift L B x u := by
      simp only [shift,v,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_add]
      abel
    rw [q,map_sub,map_smul,r,smul_eq_mul,mul_one]
    exact sub_self _
  have change_row (s : F) :
      shift L B (x+s • u) v = shift L B x v + s • (B u v + B u v) := by
    simp only [shift,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h v u,smul_add]
    abel
  apply rows (a := fun s => quad L B (x+s • u)) (v := fun s => shift L B (x+s • u) v)
    (z := B v v) (fun y => p y - p (quad L B x))
  · intro s l
    constructor
    · rw [← expand,add_assoc]
      exact i _ (K.add_mem (K.smul_mem s j) (K.smul_mem l k))
    rw [expand L B x u,change_row]
    simp only [map_add,map_smul,a.zero b j j,a.zero b k k,a.zero b j k,f,
      show p (shift L B x u) = 1 from r,smul_eq_mul,mul_one]
    abel
  rcases a.nonzero h t with n|n
  · exact Or.inl n
  right
  have l : B u v + B u v ≠ 0 := by
    rw [← two_smul F]
    exact smul_ne_zero (by decide) n
  intro s d g
  simp only [change_row,add_right_inj] at g
  exact smul_left_injective F l g

theorem Axes.slice (a : Axes K B e u) (h : ∀ a b, B a b = B b a) :
    ∃ b : V →ₗ[F] F, ∀ x, b x = 0 → ∀ A : Finset V,
      (∀ d ∈ K, value B (x+d) ∈ A) → 6 ≤ #A := by
  obtain ⟨p,z,o⟩ := separate a.free
  refine ⟨p.comp (B u + B.flip u),fun x r A i => a.six h i z ?_⟩
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.flip_apply,map_add] at r
  simp only [shift,LinearMap.id_apply,map_add,o]
  linear_combination (norm := abel) r

end Mettapedia.Combinatorics.WitnessRigidity.Plane
