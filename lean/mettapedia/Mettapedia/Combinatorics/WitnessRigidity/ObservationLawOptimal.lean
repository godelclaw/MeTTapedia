import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawCancel

/-!
# Maximal agreement while preserving a specified coarsening

Every matching coarsening permits the same full agreement mass and
the same left and right residual measures.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y Z T : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {f : X → Z} {g : Y → Z}

theorem split_plan (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (k : Z → T)
    (h : Equal p q (k ∘ f) (k ∘ g)) :
    ∃ π, Joint p q π ∧ Agrees π (k ∘ f) (k ∘ g) ∧
      ∀ (w : X × Y → ℝ) (v : X → ℝ),
        (∀ x y, f x = g y → w (x,y) = 0) →
        (∀ x y, f x ≠ g y → k (f x) = k (g y) → w (x,y) = v x) →
        mean π w = mean (rest p q f g) v := by
  obtain ⟨ρ,hρ,ha⟩ := (equal_iff (shared_nn hp hq f g) (shared_nn hq hp g f)).mp
    (shared_equal hp hq f g)
  obtain ⟨π,hπ,he⟩ := residual_plan hp hq k h
  refine ⟨ρ + π,restore hπ hρ,?_,?_⟩
  · intro x y hpos
    rcases (hρ.nn (x,y)).eq_or_lt with hz|hz
    · exact he x y (by simpa [← hz] using hpos)
    exact ha.map k x y hz
  intro w v hw hv
  have hc := mean_of_support hρ w 0 (fun x y hxy => hw x y (ha x y hxy))
  have hr := mean_of_support hπ w v
    (fun x y hxy => hv x y (residual_ne hp hq hπ hxy) (he x y hxy))
  have hm : mean (ρ+π) w = mean ρ w + mean π w := by
    simp [mean,add_mul,sum_add_distrib]
  rw [hm,hc,hr,show mean (shared p q f g) (0 : X → ℝ) = 0 from by simp [mean],zero_add]

theorem maximal_with (hp : Law p) (hq : Law q) (k : Z → T) :
    Equal p q (k ∘ f) (k ∘ g) ↔
      ∃ π, Joint p q π ∧ Agrees π (k ∘ f) (k ∘ g) ∧
        mean π (bit fun z => f z.1 ≠ g z.2) = gap p q f g := by
  constructor
  · intro h
    obtain ⟨π,hπ,ha,he⟩ := split_plan hp.nn hq.nn k h
    refine ⟨π,hπ,ha,?_⟩
    rw [he _ (fun _ => 1) (by intro x y he; simp [bit,he])
      (by intro x y hn _; simp [bit,hn])]
    simp [mean,gap]
  rintro ⟨π,hπ,ha,_⟩
  exact agree_equal hπ ha

theorem maximal (hp : Law p) (hq : Law q) (f : X → Z) (g : Y → Z) :
    ∃ π, Joint p q π ∧ mean π (bit fun z => f z.1 ≠ g z.2) = gap p q f g := by
  have h : Equal p q (fun _ => ()) (fun _ => ()) :=
    agree_equal (independent hp hq) (fun _ _ _ => rfl)
  obtain ⟨π,hπ,_,he⟩ := (maximal_with (f := f) (g := g) hp hq (fun _ => ())).mp h
  exact ⟨π,hπ,he⟩

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
