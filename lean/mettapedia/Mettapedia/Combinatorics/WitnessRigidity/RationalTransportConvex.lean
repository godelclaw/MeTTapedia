import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportMargins

/-!
# Convexity of the optimized common price minus realized individual prices
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {u : I × X × Y → ℝ} {w : X ⊕ Y → ℝ}
variable {p : X → ℝ} {q : Y → ℝ}
def score (c : X → Y → ℝ) (d : I → X → Y → ℝ)
    (u : I × X × Y → ℝ) (w : X ⊕ Y → ℝ) :=
  value (fst w) (snd w) c - ∑ i, cost (slice u i) (d i)

def gain (c : X → Y → ℝ) (d : I → X → Y → ℝ)
    (p : X → ℝ) (q : Y → ℝ) := value p q c - ∑ i, value p q (d i)

theorem law_mix (hp : Law p) {p' : X → ℝ} (hp' : Law p') {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (he : r+s = 1) : Law (r • p + s • p') := by
  refine ⟨fun x => add_nonneg (mul_nonneg hr.le (hp.nn x)) (mul_nonneg hs.le (hp'.nn x)),?_⟩
  simp [sum_add_distrib,← mul_sum,hp.total,hp'.total,he]

theorem convex [Nonempty I] {u' : I × X × Y → ℝ} {w' : X ⊕ Y → ℝ}
    (hu : Plans u w) (hv : Plans u' w') {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (he : r+s = 1) (c : X → Y → ℝ) (d : I → X → Y → ℝ) :
    score c d (r • u + s • u') (r • w + s • w') ≤
      r * score c d u w + s * score c d u' w' := by
  obtain ⟨hp,hq⟩ := hu.laws
  obtain ⟨hp',hq'⟩ := hv.laws
  obtain ⟨π,hπ,heπ⟩ := attained hp hq c
  obtain ⟨ρ,hρ,heρ⟩ := attained hp' hq' c
  have hh := value_le (law_mix hp hp' hr hs he) (law_mix hq hq' hr hs he)
    (combine (scale hπ hr.le) (scale hρ hs.le)) c
  rw [cost_add,cost_scale,cost_scale,heπ,heρ] at hh
  have hk : snd (r • w + s • w') = r • snd w + s • snd w' := by
    funext y
    simp [snd,add_comm]
  have hx (i : I) : slice (r • u + s • u') i = r • slice u i + s • slice u' i := rfl
  unfold score
  rw [hk,show fst (r • w + s • w') = r • fst w + s • fst w' from rfl]
  simp_rw [hx,cost_add,cost_scale,sum_add_distrib,← mul_sum]
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
