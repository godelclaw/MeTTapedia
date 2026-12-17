import Mettapedia.Combinatorics.WitnessRigidity.BallRigidity
import Mettapedia.Combinatorics.WitnessRigidity.LiftClosure

/-!
# Realizing bounded observations inside a promise

A certificate at x is any polynomial nonzero there whose support
fixes the observation. It can depend on x. Finite conjunction adds
degrees. If a promise determines all such polynomials, each certified
response also occurs at a point of the promise.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

open Observation
variable {X Y Z I K : Type*} [Field K] {V : Set (X → K)}
  {f : X → Y} {g : X → Z} {d e n : ℕ} {S : Set X}

def Local (V : Set (X → K)) (d : ℕ) (f : X → Y) : Prop :=
  ∀ x, ∃ p ∈ power V d, p x ≠ 0 ∧ ∀ y, p y ≠ 0 → f y = f x

def Complete (V : Set (X → K)) (n : ℕ) (S : Set X) : Prop :=
  ∀ x, x ∈ Lift.forced (power V n) S

theorem Complete.realize (h : Complete V n S) (l : Local V d f) (small : d ≤ n) (x : X) :
    ∃ y ∈ S, f y = f x := by
  obtain ⟨p,hp,nz,forces⟩ := l x
  by_contra! no
  exact nz (h x p (power_mono small hp) fun y hy => by_contra fun a => no y hy (forces y a))

theorem Local.mono (h : Local V d f) (le : d ≤ e) : Local V e f := by
  intro x
  obtain ⟨p,hp,b⟩ := h x
  exact ⟨p,power_mono le hp,b⟩

theorem Local.post (h : Local V d f) (uses : ∀ x y, f x = f y → g x = g y) :
    Local V d g := by
  intro x
  obtain ⟨p,hp,b,t⟩ := h x
  exact ⟨p,hp,b,fun y ne => uses y x (t y ne)⟩

theorem Local.joint (a : Local V d f) (b : Local V e g) :
    Local V (d+e) (fun x => (f x,g x)) := by
  intro x
  obtain ⟨p,hp,bp,tp⟩ := a x
  obtain ⟨q,hq,bq,tq⟩ := b x
  refine ⟨_,multiply hp hq,mul_ne_zero bp bq,fun y ne => Prod.ext ?_ ?_⟩
  · exact tp _ (left_ne_zero_of_mul ne)
  exact tq _ (right_ne_zero_of_mul ne)

theorem Local.fixed (y : Y) : Local V 0 (fun _ => y) :=
  fun _ => ⟨_,constant 1,one_ne_zero,fun _ _ => rfl⟩

theorem Local.family (A : Finset I) (u : I → X → Y) (c : I → ℕ)
    (h : ∀ i ∈ A, Local V (c i) (u i))
    (uses : ∀ x y, (∀ i ∈ A, u i x = u i y) → g x = g y) :
    Local V (∑ i ∈ A, c i) g := by
  classical
  intro x
  have entry (i : I) : ∃ p ∈ power V (c i), p x ≠ 0 ∧
      ∀ y, p y ≠ 0 → i ∈ A → u i y = u i x := by
    by_cases m : i ∈ A
    · obtain ⟨p,hp,nz,force⟩ := h i m x
      exact ⟨p,hp,nz,fun y ne _ => force y ne⟩
    exact ⟨_,constant 1,one_ne_zero,fun _ _ hi => (m hi).elim⟩
  choose p hp nz force using entry
  refine ⟨_,product A p c (fun i _ => hp i),prod_ne_zero_iff.mpr (fun i _ => nz i),?_⟩
  intro y ne
  exact uses y x fun i m => force i y (prod_ne_zero_iff.mp ne i m) m

theorem Local.binary {u : X → K} (a : u ∈ power V d) (bit : ∀ x, u x = 0 ∨ u x = 1) :
    Local V d u := by
  intro x
  rcases bit x with z|o
  · refine ⟨_,(power V d).sub_mem (constant 1) a,by simp [z],?_⟩
    intro y ne
    rw [z]
    exact (bit y).resolve_right (fun v => ne (by simp [v]))
  exact ⟨_,a,by simp [o],fun y ne => ((bit y).resolve_left ne).trans o.symm⟩

theorem Local.ternary {W : Set (X → F)} {u : X → F} (h : u ∈ power W d) :
    Local W (d+d) u := by
  have zero : ∀ t : F, 1-t*t ≠ 0 → t = 0 := by decide
  intro x
  have m := (power W d).sub_mem h (constant (u x))
  refine ⟨_,(power W (d+d)).sub_mem (constant 1) (multiply m m),by simp,?_⟩
  intro y ne
  exact sub_eq_zero.mp (zero (u y-u x) ne)

section Binary

variable [Fintype I] [DecidableEq I]

def ball (I : Type*) (n : ℕ) : Set (Finset I) := {u | u.card ≤ n}

theorem complete_ball (K : Type*) [Field K] (I : Type*) [Fintype I] [DecidableEq I]
    (n : ℕ) : Complete (bits K (id : Finset I → Finset I)) n (ball I n) := by
  intro z f deg vanish
  exact ball_determines (p := (Subtype.val : Ball I n → Finset I)) K
    (fun s hs => ⟨⟨s,hs⟩,rfl⟩) z f (power_id.mp deg)
      (by rintro _ ⟨x,rfl⟩; exact vanish _ x.property)

omit [Fintype I] in
theorem bit_local (K : Type*) [Field K] (i : I) :
    Local (bits K (id : Finset I → Finset I)) 1 (fun s => decide (i ∈ s)) := by
  have h := Local.binary (read_bit K (id : Finset I → Finset I) i)
    (by intro s; by_cases m : i ∈ s <;> simp [bit,m])
  exact h.post (fun x y e => by simpa [bit] using (congrArg (· = (1:K)) e).to_iff)

end Binary
end Mettapedia.Combinatorics.WitnessRigidity.Access
