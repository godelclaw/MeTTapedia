import Mettapedia.Combinatorics.WitnessRigidity.DisplacementProduct
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

/-!
# Making a hidden change observable by one translation

Adjoin a scalar s, and report both s and its product with the input.
At s = 0 the old observation is unchanged. The translation by one
now makes every input difference readable.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Displacement
open Finset
variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y]

def Polar {V Y : Type*} [AddCommGroup V] [AddCommGroup Y] (f : V → Y) (H : V → V → Y) :=
  (∀ x y, f (x+y) = f x + f y - f 0 + H x y) ∧
  (∀ x y t, H (x-y) t = H x t - H y t)

variable (K) in
def reveal (f : V → Y) (v : V × K) := (f v.1,v.2,v.2 • v.1)

variable {f : V → Y} {H : V → V → Y}

def augmented (H : V → V → Y) (v w : V × K) : Y × K × V :=
  (H v.1 w.1,0,v.2 • w.1 + w.2 • v.1)

theorem augmented_polar (p : Polar f H) : Polar (reveal K f) (augmented H) := by
  constructor
  · intro x y
    apply Prod.ext (p.1 _ _)
    apply Prod.ext
    · simp [reveal,augmented]
    simp only [reveal,augmented,Prod.snd_add,Prod.snd_sub,Prod.fst_add,Prod.snd_zero,
      Prod.fst_zero,add_smul,smul_add,zero_smul]
    abel
  intro x y t
  apply Prod.ext (p.2 _ _ _)
  apply Prod.ext
  · simp [augmented]
  simp only [augmented,Prod.snd_sub,Prod.fst_sub,sub_smul,smul_sub]
  abel

theorem response_eq (p : Polar f H) {x y : V} (a : f x = f y) (t : V) :
    response f x y t = H (x-y) t := by
  rw [response,p.1,p.1,a,p.2]
  abel

theorem revealed (p : Polar f H) {x y : V × K} (a : reveal K f x = reveal K f y)
    (t : V × K) : response (reveal K f) x y t = (H (x.1-y.1) t.1,0,t.2 • (x.1-y.1)) := by
  have b : x.2 = y.2 := congrArg (fun v => v.2.1) a
  rw [response_eq (augmented_polar p) a]
  simp [augmented,b]

variable {Z : Type*} {A : Finset Z}

theorem exact_reveal (p : Polar f H) (interpret : Z → V) (encode : V → Z)
    (back : ∀ a ∈ A, encode (interpret a) = a)
    (sufficient : ∀ x y, f x = f y → ∃ a ∈ A, interpret a = x-y)
    (one : ∃ c, ∀ a ∈ A, ∃ x y, f x = c ∧ f y = c ∧ x-y = interpret a) :
    Exact (reveal K f) A := by
  constructor
  · refine ⟨fun a t => (H (interpret a) t.1,0,t.2 • interpret a), fun x y h => ?_⟩
    obtain ⟨a,i,j⟩ := sufficient x.1 y.1 (congrArg Prod.fst h)
    exact ⟨a,i,fun t => by simp only [revealed p h,j]⟩
  obtain ⟨c,u⟩ := one
  refine ⟨(c,0,0),(0,1),fun r => encode r.2.2, fun a ha => ?_⟩
  obtain ⟨x,y,i,j,k⟩ := u a ha
  have l : reveal K f (x,0) = (c,0,0) := by simp [reveal,i]
  have r : reveal K f (y,0) = (c,0,0) := by simp [reveal,j]
  refine ⟨(x,0),(y,0),l,r,?_⟩
  rw [revealed p (l.trans r.symm)]
  simpa only [one_smul,k] using back a ha

end Mettapedia.Combinatorics.WitnessRigidity.Displacement
