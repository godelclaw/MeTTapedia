import Mettapedia.Combinatorics.WitnessRigidity.LocalProbeDegree

/-!
# Products of affine readings
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
open scoped Classical
open Finset
variable {X J K : Type*} [Field K] {S : Finset X} {move : J → X → X}
  {weight : J → X → K} {d : ℕ} {p q : X → K}

def Affine (S : Finset X) (move : J → X → X) (weight : J → X → K) (f : X → K) :=
  ∀ i, ∃ a : K, ∀ x ∈ S, f (move i x) - f x = weight i x * a

theorem Affine.one (h : Affine S move weight p) : Degree S move weight 1 p := by
  rw [Degree]
  intro i
  obtain ⟨a,t⟩ := h i
  exact ⟨_,constant a 0,t⟩

theorem Degree.scale (h : Degree S move weight d p) (a : K) :
    Degree S move weight d (fun x => a * p x) := by
  induction d generalizing p with
  | zero =>
    simp only [Degree] at *
    intro x u y v
    rw [h x u y v]
  | succ n ih =>
    rw [Degree] at h ⊢
    intro i
    obtain ⟨g,b,t⟩ := h i
    refine ⟨_,ih b,fun x u => ?_⟩
    rw [← mul_sub,t x u,mul_left_comm]

theorem Affine.mul (sys : System S move weight) (w : ∀ i, Affine S move weight (weight i))
    (h : Affine S move weight p) (g : Degree S move weight d q) :
    Degree S move weight (d+1) (fun x => p x * q x) := by
  induction d generalizing p q with
  | zero =>
    rw [Degree] at g
    simp only [Degree]
    intro i
    obtain ⟨a,t⟩ := h i
    refine ⟨fun x => a*q x,?_,fun x u => ?_⟩
    · intro x u y v
      exact congrArg (a*·) (g x u y v)
    rw [g _ (sys.inside i x u) x u,← sub_mul,t x u,mul_assoc]
  | succ n ih =>
    rw [Degree]
    intro i
    obtain ⟨a,t⟩ := h i
    obtain ⟨f,b,r⟩ := (show ∀ j, ∃ f, Degree S move weight n f ∧
        ∀ x ∈ S, q (move j x) - q x = weight j x * f x by rwa [Degree] at g) i
    refine ⟨_,(ih h b).add ((g.add (ih (w i) b)).scale a),fun x u => ?_⟩
    rw [sub_eq_iff_eq_add.mp (t x u),sub_eq_iff_eq_add.mp (r x u)]
    ring

end Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
