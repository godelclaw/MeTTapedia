import Mettapedia.Combinatorics.WitnessRigidity.ResamplingContext

/-!
# Three ways to describe the same resampled pair

The letters a,b denote the average logarithms of the order and image
size of a doubly restricted kernel. The second endpoint of the pair
can carry its own values a' and b'.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit

structure Profile (β U T L C D a b a' b' : ℝ) : Prop where
  left : U + L ≤ 2*T - b + a
  right : U + L ≤ 2*T - b' + a'
  inside : U + L ≤ 2*T + b - β*(a+a'-U)
  outside : U + L ≤ 2*T + b' - β*(a'+a-U)
  growth : β*a' ≤ b'
  tilt : U + L ≤ 2*T + b + D - C - (1-β*(1-β))*a

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

theorem test (h : Regular f H) (s : GroupSet S) {l : X → X × X → ℝ}
    (c : ∀ x ∈ S, Code (same (ker H S x) f) (l x)) :
    U h s + L h s ≤ (sample h s).mean (fun t => l t.1 t.2) := by
  have t := conditional (h.mass_pos s) c
  rw [Law.add] at t
  exact t

def localSize (h : Regular f H) (s : GroupSet S) :=
  (sample h s).mean (fun t => log #(ker H (ker H S t.1) (shift t.2)))

theorem profile (h : Regular f H) (s : GroupSet S)
    {β : ℝ} (p : Growth f S β) (lo : 1 ≤ 2*β) (hi : β ≤ 1) :
    ∃ b a' b', Profile β (U h s) (T h s) (L h s) (commonSize h s) (differenceSize h s)
      (localSize h s) b a' b' := by
  let V (t : X × X × X) := ker H (ker H S t.1) (shift t.2)
  let W (t : X × X × X) := ker H (ker H S t.1) (partner (ker H S t.1) f t.2)
  let P := sample h s
  refine ⟨P.mean (fun t => log #((V t).image f)),
    P.mean (fun t => log #(W t)), P.mean (fun t => log #((W t).image f)), ?_⟩
  have k (x : X) := h.space s x
  have b : 0 ≤ β := by linarith
  have d (x : X) := direct h (k x)
  have n (x : X) := nested h (k x) (lessen p (filter_subset _ _)) b
  constructor
  · have u := test h s (fun x _ => paired h (k x) (d x))
    simp only [Law.add,Law.sub,Law.scale] at u
    exact u
  · have u := test h s (fun x _ => paired h (k x) (exchange h (d x)))
    simp only [Law.add,Law.sub,Law.scale] at u
    exact u
  · have u := test h s (fun x _ => paired h (k x) (n x))
    simp only [Law.add,Law.sub,Law.scale] at u
    exact u
  · have u := test h s (fun x _ => paired h (k x) (exchange h (n x)))
    simp only [Law.add,Law.sub,Law.scale] at u
    exact u
  · rw [← Law.scale]
    apply P.le
    intro t _
    exact p (W t) (Subset.trans (filter_subset _ _) (filter_subset _ _)) (h.space (k t.1) _)
  · have u := test h s (fun x _ => weighted_pair h s (k x) (filter_subset _ _) p lo hi)
    simp only [Law.add,Law.sub,Law.scale] at u
    exact u

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
