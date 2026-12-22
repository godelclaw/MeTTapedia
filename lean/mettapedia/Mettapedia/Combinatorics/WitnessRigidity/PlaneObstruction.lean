import Mettapedia.Combinatorics.WitnessRigidity.PlaneSix

/-!
# Planes remaining in a smallest counterexample

Inside any invariant plane all products must lie in a line which
annihilates the plane, or all products must be zero.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Plane
open Finset Module Peirce Mettapedia.Combinatorics.WitnessRigidity.Flag
open scoped Classical

section
variable {X Y Z : Type*} {A D : Finset X} {g : X → Z} {f : X → Y}

theorem supplement (h : Refines g f) (u : D ⊆ A) {a b : ℕ}
    (base : ∀ x ∈ A, a ≤ #(children A f g (f x)))
    (more : ∀ x ∈ D, a + b ≤ #(children A f g (f x))) :
    #(A.image f) * a + #(D.image f) * b ≤ #(A.image g) := by
  have t : ∑ y ∈ A.image f, (a + if y ∈ D.image f then b else 0) =
      #(A.image f) * a + #(D.image f) * b := by
    rw [sum_add_distrib,← sum_filter,show (A.image f).filter (· ∈ D.image f) =
      D.image f by ext y; simp only [mem_filter,and_iff_right_iff_imp]; exact fun j => image_mono f u j]
    simp
  rw [← h.count A,← t]
  apply sum_le_sum
  intro y i
  split_ifs with j
  · obtain ⟨x,k,rfl⟩ := mem_image.mp j
    exact more _ k
  obtain ⟨x,k,rfl⟩ := mem_image.mp i
  rw [add_zero]
  exact base _ k

end

variable {V Y : Type*} [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]
  {K T : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

variable [Fintype V]

theorem third_bound (s : Smaller V) (h : ∀ x y, B x y = B y x) (i : Stable K B)
    (r : finrank F K = 2) (t : Third K B) :
    2 ^ finrank F V ≤ #(univ.image (value B)) := by
  by_cases q : Two K B
  · exact ideal s h i r q
  obtain ⟨e,u,a⟩ := t.axes h q i r
  obtain ⟨b,g⟩ := a.slice h
  have n : K ≠ ⊥ := fun l => by rw [l,finrank_bot] at r; omega
  have w : Wide K (read K B) := s.project n h
  have l : Refines (value B) (read K B) := fun _ _ z => congrArg K.mkQ z
  have m (x : V) (d : V) (j : d ∈ K) :
      value B (x+d) ∈ children univ (read K B) (value B) (read K B x) :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,i.blind h x d j⟩)
  have f := supplement (a := 2) (b := 4) l (subset_univ (points b.ker))
    (fun x _ => same t (m x))
    (fun x j => g x (LinearMap.mem_ker.mp (mem_points.mp j)) _ (m x))
  have p := w ⊤
  have z := w b.ker
  have k := Nat.pow_le_pow_right (show 0 < 2 by decide) (restrict ⊤ K b)
  rw [inf_eq_right.mpr le_top,pow_succ] at k
  have v : visible ⊤ K + 2 = finrank F V := by
    rw [visible,inf_eq_right.mpr le_top,finrank_top]
    have o := Submodule.finrank_le K
    omega
  rw [show points (⊤ : Submodule F V) = univ by ext; simp] at p
  rw [← v,pow_add]
  omega

theorem obstruction (s : Smaller V) (h : ∀ x y, B x y = B y x)
    (n : #(univ.image (value B)) < 2 ^ finrank F V)
    (i : Stable K B) (r : finrank F K = 2) :
    ¬Two K B ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, B (B x y) z = 0 := by
  have a : ∀ x ∈ K, ∀ y ∈ K, B (B x x) y = 0 := by
    intro x j y k
    by_contra v
    exact n.not_ge (third_bound s h i r ⟨x,j,y,k,v⟩)
  refine ⟨fun q => n.not_ge (ideal s h i r q),?_⟩
  intro x j y k z o
  have t := a _ (K.add_mem j k) z o
  simp only [map_add,LinearMap.add_apply,h y x,a x j z o,a y k z o,zero_add,add_zero] at t
  rw [← two_smul F] at t
  exact (smul_eq_zero.mp t).resolve_left (by decide)

end Mettapedia.Combinatorics.WitnessRigidity.Plane
