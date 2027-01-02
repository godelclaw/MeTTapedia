import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportFour
import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportCut

/-!
# A rooted description by binary distinctions

At each positive height the points still present form disjoint clusters.
A strict preference of any one such split is strict for the full cost.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X : Type*} {d : X → X → ℝ} {r : X} {t : ℝ}

def share (d : X → X → ℝ) (r x y : X) := (d x r + d y r - d x y)/2

def ball (d : X → X → ℝ) (r : X) (t : ℝ) (z x : X) : Prop := t ≤ share d r z x

namespace Four

theorem symm (h : Four d) (r x y : X) : share d r x y = share d r y x := by
  unfold share
  rw [h.2.1 x y, add_comm]

theorem share_min (h : Four d) (r x y z : X) :
    min (share d r x z) (share d r z y) ≤ share d r x y := by
  have ha := h.2.2 x y z r
  rw [h.2.1 y z] at ha
  unfold share
  rw [min_le_iff]
  rcases le_max_iff.mp ha with ha|ha
  · left; linarith
  right; linarith

theorem share_nn (h : Four d) (r x y : X) : 0 ≤ share d r x y := by
  simpa [share,h.1,h.2.1 r y] using h.share_min r x y r

theorem inside (h : Four d) {x y z : X} (hx : ball d r t z x) (hy : ball d r t z y) :
    ball d r t x y :=
  (le_min ((h.symm r z x) ▸ hx : t ≤ share d r x z) hy).trans (h.share_min r x y z)

theorem ball_eq (h : Four d) {x z : X} (hx : ball d r t z x) :
    ball d r t z = ball d r t x := by
  have hx' : ball d r t x z := by unfold ball; rw [h.symm r x z]; exact hx
  exact funext fun _ => propext ⟨h.inside hx,h.inside hx'⟩

theorem favors (h : Four d) {z x y u v : X} (hx : ball d r t z x) (hy : ball d r t z y)
    (hu : ¬ball d r t z u) (hv : ¬ball d r t z v) : Prefers d x y u v := by
  have hxy : t ≤ share d r x y := h.inside hx hy
  rw [h.ball_eq hx] at hv
  rw [h.ball_eq hy] at hu
  have h₁ := lt_of_not_ge (show ¬ t ≤ share d r x v from hv)
  have h₂ := lt_of_not_ge (show ¬ t ≤ share d r y u from hu)
  rw [h.symm r y u] at h₂
  have h₃ := h.share_min r u x y
  have h₄ := h.share_min r u v x
  have h₅ : min (share d r u y) (share d r x v) ≤ share d r u v :=
    le_trans (min_le_min (le_trans (le_min le_rfl (h₂.le.trans hxy))
      (by rw [h.symm r x y]; exact h₃)) le_rfl) h₄
  rcases min_le_iff.mp h₅ with h₅ | h₅ <;>
    unfold Prefers <;> unfold share at * <;> linarith

theorem Stable_ball {π : X × X → ℝ} (h : Four d) (hs : Stable π d) (r z : X) (t : ℝ) :
    Stable π (split (ball d r t z) (ball d r t z)) := by
  intro x y u v hx hu hf
  apply hs x y u v hx hu
  rw [split_prefers] at hf
  by_cases hh : ball d r t z x
  · exact h.favors hh (hf.1.mp hh) (by tauto) (by tauto)
  have htu : ball d r t z u := by
    by_contra hn
    exact hf.2.2 (iff_of_false hh hn)
  have ha := h.favors htu (hf.2.1.mp htu) hh (mt hf.1.mpr hh)
  unfold Prefers at *
  linarith

end Four


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
