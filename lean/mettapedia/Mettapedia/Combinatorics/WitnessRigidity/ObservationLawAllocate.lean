import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawBlend

/-!
# When every one-coordinate deletion can be matched

Sample the exceptional coordinate independently of the left world.
This works simultaneously for every menu of probes selected as a
function of that world, even if the sampler sees the entire world.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}

def omitAt (i : I) (z : ∀ j, A j) (j : {j // j ≠ i}) : A j.val := z j.val

def Deletions (p : X → ℝ) (q : Y → ℝ) (f : X → ∀ i, A i) (g : Y → ∀ i, A i) :=
  ∀ i, Equal p q (omitAt i ∘ f) (omitAt i ∘ g)

def caught (f : X → ∀ i, A i) (g : Y → ∀ i, A i) (Q : X → Finset I) (z : X × Y) :=
  ∃ i ∈ Q z.1, f z.1 i ≠ g z.2 i

omit [Fintype X] [Fintype Y] in
theorem caught_only {i : I} (Q : X → Finset I) {x : X} {y : Y}
    (hne : f x ≠ g y) (he : omitAt i (f x) = omitAt i (g y)) :
    caught f g Q (x,y) ↔ i ∈ Q x := by
  have ha (j : I) (hj : j ≠ i) : f x j = g y j := congrFun he ⟨j,hj⟩
  constructor
  · rintro ⟨j,hj,hn⟩
    have hij := of_not_not fun hji => hn (ha j hji)
    exact hij ▸ hj
  intro hi
  refine ⟨i,hi,fun hh => hne ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    exact hh
  exact ha j hj

theorem single_exception (hp : Law p) (hq : Law q) (h : Deletions p q f g) (i : I) :
    ∃ π, Joint p q π ∧ ∀ Q : X → Finset I,
      mean π (bit (caught f g Q)) = mean (rest p q f g) (bit fun x => i ∈ Q x) := by
  obtain ⟨π,hπ,_,he⟩ := split_plan (f := f) (g := g) hp.nn hq.nn (omitAt i) (h i)
  refine ⟨π,hπ,fun Q => he _ _ ?_ ?_⟩
  · intro x y he
    simp [bit,caught,he]
  intro x y hn ha
  simp [bit,caught_only Q hn ha]

variable [Fintype I]

def weight (u : I → ℝ) (s : Finset I) : ℝ := ∑ i ∈ s, u i

theorem allocate (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    {u : I → ℝ} (hu : Law u) :
    ∃ π, Joint p q π ∧ ∀ Q : X → Finset I,
      mean π (bit (caught f g Q)) = mean (rest p q f g) (fun x => weight u (Q x)) := by
  choose P hP he using single_exception hp hq h
  refine ⟨_,blend_joint hu hP,?_⟩
  intro Q
  rw [blend_mean]
  simp_rw [fun i => he i Q]
  rw [exchange u _ (fun i => bit fun x => i ∈ Q x)]
  congr 1
  funext x
  simp [weight,bit,mul_ite]

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
