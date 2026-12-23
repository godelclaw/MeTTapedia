import Mettapedia.Combinatorics.WitnessRigidity.ResamplingDirections

/-!
# Describing a change when the reading stays fixed

The recipient already knows the context x. Code lengths may depend
on it and need only satisfy the Kraft bound on actual differences.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

def changes (S : Finset X) (f : X → Y) := (same S f).image shift

theorem changed (h : Regular f H) (s : GroupSet S) {l : X → ℝ}
    (c : Code (changes S f) l) :
    Code (same S f) (fun t => l (shift t) + log #(ker H S (shift t))) := by
  apply c.branch (m := fun t => log #(ker H S (shift t))) shift
    (fun t ht => mem_image_of_mem _ ht)
  intro w _
  let R := (same S f).filter fun t => shift t = w
  have b : #R ≤ #(ker H S w) := by
    by_cases q : R.Nonempty
    · obtain ⟨a,ha⟩ := q
      obtain ⟨i,e⟩ := mem_filter.mp ha
      apply card_le_card_of_injOn (fun t => t.1 - a.1)
      · intro t j
        obtain ⟨k,r⟩ := mem_filter.mp j
        rw [← r]
        exact coset h s k i (r.trans e.symm)
      · intro t j u k h
        have m := sub_left_inj.mp h
        have n := (mem_filter.mp j).2.trans (mem_filter.mp k).2.symm
        unfold shift at n
        rw [m] at n
        exact Prod.ext m (sub_right_inj.mp n)
    · rw [not_nonempty_iff_eq_empty.mp q,card_empty]
      exact Nat.zero_le _
  exact (Code.size b).mono (by intro t ht; rw [(mem_filter.mp ht).2])

theorem price {D N R u t l c d a b a' b' Q : ℝ}
    (i : Bounds rate D N R u t l c) (j : Profile rate u t l c d a b a' b')
    (low : 5000*N ≤ 2929*D) (pos : 0 ≤ D) (q : u + l ≤ Q + a) :
    467 * D ≤ 1000 * Q := by
  rcases i with ⟨e,pack,ov,fib,pair⟩
  rcases j with ⟨lft,rgt,ins,out,g,tilt⟩
  unfold rate at *
  linarith

theorem message (h : Regular f H) (s : GroupSet S) (small : Small #S #(S.image f))
    (l : X → X → ℝ) (c : ∀ x ∈ S, Code (changes (ker H S x) f) (l x)) :
    467 * log #S ≤ 1000 * (sample h s).mean (fun t => l t.1 (shift t.2)) := by
  have p := universal h S
  obtain ⟨_,_,_,j⟩ := profile h s p (by norm_num [rate]) (by norm_num [rate])
  have q := test h s (fun x hx => changed h (h.space s x) (c x hx))
  rw [Law.add] at q
  exact price (bounds h s p (by norm_num [rate])) j (threshold f s small)
    (log_nonneg (by exact_mod_cast s.pos)) q

theorem alternatives (h : Regular f H) (s : GroupSet S) (small : Small #S #(S.image f)) :
    467 * log #S ≤
      1000 * (sample h s).mean (fun t => log #(changes (ker H S t.1) f)) :=
  message h s small (fun x _ => log #(changes (ker H S x) f)) (fun _ _ => Code.size le_rfl)

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
