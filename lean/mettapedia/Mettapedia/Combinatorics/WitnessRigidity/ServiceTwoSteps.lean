import Mettapedia.Combinatorics.WitnessRigidity.ServiceSlices

/-!
# Equality along either order of service for product requests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {X' Z' Y' : Type*} [Fintype X'] [Fintype Z'] [Preorder Y']
variable {d' : X' → Y'} {s' : Z' → Y'} {p' q' : ℕ} {a : Finset (X × X')}

omit [Fintype X] [Fintype X'] in
theorem pair_mem {z : Z} {w : Z'} :
    (z,w) ∈ access (Prod.map d d') (Prod.map s s') a ↔
      ∃ x y, (x,y) ∈ a ∧ d x ≤ s z ∧ d' y ≤ s' w := by
  simp only [mem_access,Prod.exists,Prod.map_apply,Prod.mk_le_mk]

theorem two_steps (d : X → Y) (s : Z → Y) (d' : X' → Y') (s' : Z' → Y')
    (a : Finset (X × X')) :
    access (Prod.map d d') (Prod.map s s') a = step d' s' (step d s a) := by
  ext ⟨z,w⟩
  simp only [pair_mem,mem_step]
  grind

omit [Fintype X] [Fintype X'] in
theorem flip_access (d : X → Y) (s : Z → Y) (d' : X' → Y') (s' : Z' → Y')
    (a : Finset (X × X')) :
    access (Prod.map d' d) (Prod.map s' s) (flip a) =
      flip (access (Prod.map d d') (Prod.map s s') a) := by
  ext ⟨w,z⟩
  simp only [mem_flip,pair_mem]
  grind

omit [Fintype X] [Fintype X'] in
theorem Tight.flip_pair
    (ha : Tight (Prod.map d d') (Prod.map s s') (p*p') (q*q') a) :
    Tight (Prod.map d' d) (Prod.map s' s) (p'*p) (q'*q) (flip a) := by
  unfold Tight at *
  rw [flip_access,flip_card,flip_card,mul_comm q',mul_comm p']
  exact ha

theorem Tight.fibers (h : Factor d s p q) (h' : Factor d' s' p' q') (hq' : 0 < q')
    (ha : Tight (Prod.map d d') (Prod.map s s') (p*p') (q*q') a) :
    ∀ y, Tight d s p q (fiber a y) := by
  apply (step_eq h a).mp
  apply le_antisymm (step_bound h a)
  have he := step_bound h' (step d s a)
  rw [← two_steps] at he
  apply Nat.le_of_mul_le_mul_right _ hq'
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right p he).trans
  unfold Tight at ha
  rw [mul_assoc,mul_comm p',mul_assoc,ha]

theorem step_fibers (h' : Factor d' s' p' q')
    (ht : ∀ x, Tight d' s' p' q' (fiber (flip a) x)) (z : Z) :
    Tight d' s' p' q' (fiber (step d s a) z) := by
  let c := univ.filter (fun x => d x ≤ s z)
  have he : fiber (step d s a) z = c.biUnion (fiber (flip a)) := by
    ext y
    simp [c,mem_fiber,mem_step,mem_flip,and_comm]
  rw [he]
  exact tight_union _ _ h' fun i _ => ht i

theorem tensor_iff (h : Factor d s p q) (h' : Factor d' s' p' q')
    (hq : 0 < q) (hq' : 0 < q') :
    Tight (Prod.map d d') (Prod.map s s') (p*p') (q*q') a ↔
      (∀ y, Tight d s p q (fiber a y)) ∧ (∀ x, Tight d' s' p' q' (fiber (flip a) x)) := by
  constructor
  · exact fun ha => ⟨ha.fibers h h' hq',ha.flip_pair.fibers h' h hq⟩
  rintro ⟨hl,hr⟩
  have he := (step_eq h a).mpr hl
  have hf := (step_eq h' (step d s a)).mpr (step_fibers h' hr)
  unfold Tight
  rw [two_steps,← mul_assoc,he,mul_right_comm,hf,mul_assoc,mul_comm p']

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
