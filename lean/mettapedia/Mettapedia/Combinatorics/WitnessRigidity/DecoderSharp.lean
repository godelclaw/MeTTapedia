import Mettapedia.Combinatorics.WitnessRigidity.DecoderPlane

/-!
# Sharp cost of every width-optimal quadratic encoder

The branch label is an affine reading of the physical bits together
with the code. This holds even when no individual code bit is a label.
The degree of encoding therefore cannot fall below the degree of the
label, and the explicit shortest code attains the bound.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation.Faces

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {c : State ι → Finset J} {q : Finset J → Finset (Bool × ι)}
  {b : Bool} {V : Set (State ι → F)} {d e : ℕ}

omit [Fintype ι] in
theorem label_of_arm
    (u : (fun x : State ι => if x.1 = b then (1:F) else 0) ∈ power V e) :
    (fun x : State ι => bit F none (code x)) ∈ power V e := by
  cases b
  · convert (power V e).sub_mem (constant 1) u using 1
    funext x
    cases t : x.1 <;> simp [code,bit,t]
  · simpa [code,bit] using u

theorem Short.label_of_pin (h : Short c q)
    (read : ∀ j, (fun x => bit F j (c x)) ∈ power V e)
    (j : J) (a : Bool)
    (fixed : ∀ s : {s : Finset ι // s ≠ ∅}, literal j a (c (b,s)) = 1) :
    (fun x : State ι => bit F none (code x)) ∈ power V e := by
  have opp := h.opposite (literal_values j a) (v := fun _ => 1) (fun _ => .inr rfl)
    (literal_linear ..) (LinearForm.const _) (half_literal j a (fun _ _ _ => rfl)) fixed
  have exact' : (fun x : State ι => if x.1 = b then (1:F) else 0) =
      fun x => literal j a (c x) := by
    funext ⟨t,s⟩
    change (if t = b then (1:F) else 0) = _
    by_cases g : t = b
    · simp [g,fixed s]
    have w : t = !b := by cases b <;> cases t <;> simp_all
    rw [ite_eq_right g,w]
    simpa [eq_comm] using opp s
  apply label_of_arm (b := b)
  rw [exact']
  cases a
  · exact read j
  · exact (power V e).sub_mem (constant 1) (read j)

theorem Short.label (h : Short c q)
    (read : ∀ j, (fun x => bit F j (c x)) ∈ power V e)
    (phys : ∀ i, (fun x => bit F i (physical x)) ∈ power V e) :
    (fun x : State ι => bit F none (code x)) ∈ power V e := by
  obtain ⟨u,i,j,k,a,t,ne,pin⟩ := h.pin
  rcases h.split (literal_values j a) (literal_linear ..) (b := u) (i := i)
      (fun s g => (pin s g).1) with p|p
  · exact h.label_of_pin read _ _ p
  rcases h.split (literal_values k t) (literal_linear ..) (b := u) (i := i)
      (fun s g => (pin s g).2) with v|v
  · exact h.label_of_pin read _ _ v
  have half : Half (literal j a) (literal k t) := by
    apply half_literal
    intro x y g
    have m : k ∈ x ↔ k ∈ y := by simpa [ne.symm] using (congrArg (fun z => k ∈ z) g).to_iff
    simp [literal,bit,m]
  have opp := h.opposite (literal_values j a) (literal_values k t)
    (literal_linear ..) (literal_linear ..) half (b := u) (fun s => (p s).trans (v s).symm)
  have both (k : J) (w : Bool) : (fun x => literal k w (c x)) ∈ power V e := by
    cases w
    · exact read _
    · exact (power V e).sub_mem (constant 1) (read _)
  let A (x : State ι) := bit F (u,i) (physical x)
  have sum : (fun x : State ι => if x.1 = u then (1:F) else 0) =
      ((fun _ => (1:F)) - ((fun x => literal j a (c x)) + (fun x => literal k t (c x)))) +
      (A + A) := by
    funext ⟨b,s⟩
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases g : b = u
    · subst b
      simp [p s,v s,A,physical,bit]
    have w : b = !u := by cases b <;> cases u <;> simp_all
    subst b
    rw [opp s]
    simp [A,physical,bit]
  apply label_of_arm (b := u)
  rw [sum]
  exact (power V e).add_mem ((power V e).sub_mem (constant 1)
    ((power V e).add_mem (both j a) (both k t))) ((power V e).add_mem (phys (u,i)) (phys (u,i)))

theorem shortest (size : Fintype.card J = Fintype.card ι + 1)
    (big : 5 ≤ Fintype.card ι) (dec : Decodes (source F ι) c 2) :
    ∃ q, Short c q := by
  obtain ⟨q,d⟩ := dec.extend (filled dec.inj size (by omega) _)
  exact ⟨_,size,big,dec.inj,d⟩

theorem sharp (size : Fintype.card J = Fintype.card ι + 1)
    (big : 5 ≤ Fintype.card ι) (dec : Decodes (source F ι) c 2)
    (enc : EncodesAt (source F ι) c e) : Fintype.card ι ≤ e := by
  obtain ⟨q,h⟩ := shortest size big dec
  have tag := h.label (V := source F ι) (e := max 1 e)
    (fun j => power_mono (le_max_right ..) (enc j))
    (fun i => power_mono (le_max_left ..) (read_bit _ _ _))
  have := (tag_cost F).mp tag
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Observation.Faces
