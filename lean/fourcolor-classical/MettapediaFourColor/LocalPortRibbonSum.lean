import MettapediaFourColor.LocalPortRibbonSpace
import MettapediaFourColor.LocalPortTriadMoments

/-!
# An arbitrary weighted sum of triangle constraints detects a two-switch repair
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Blink
variable {W : Type} {G : SimpleGraph W} {x y i j u v r s t : W} {p q l : W → Ink}
  {a b c d k : Ink} {z : Fin 5 → W} {n : ℕ}


open Triad.Gram

variable {A : Type*} [AddCommGroup A] {M : W → Prop}
  {I : Type*} [Fintype I]

def atSite (t : W) (a : A) (v : W) := if t = v then a else 0

def deposit (h : I → Spot G) (w : I → A) (v : W) : A :=
  ∑ e, (atSite (h e).i (w e) v + atSite (h e).j (w e) v + atSite (h e).k (w e) v)

def Clear (M : W → Prop) (h : I → Spot G) :=
  ∀ e, ¬ M (h e).i ∧ ¬ M (h e).j ∧ ¬ M (h e).k

/-- Only boundary sites can carry nonzero totals, and at least one must. -/
def Signal (z : Fin 5 → W) (d : W → A) :=
  (∀ i, d i ≠ 0 → i = z 1 ∨ i = z 2 ∨ i = z 3 ∨ i = z 4) ∧ ∃ i, d i ≠ 0

variable [Fintype W]

theorem evaluate (f : W → ℤ) (i : W) (a : A) :
    ∑ j, f j • atSite i a j = f i • a := by
  simp [atSite,smul_ite]

theorem cancel (h : I → Spot G) (w : I → A) (clear : Clear M h)
    {f : W → ℤ} (test : TriangleSums G M f) : ∑ i, f i • deposit h w i = 0 := by
  simp only [deposit,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  obtain ⟨a,b,c⟩ := clear e
  have t := test (h e).ij (h e).jk (h e).ki a b c
  simp only [smul_add,Finset.sum_add_distrib,evaluate,← add_smul,t,zero_smul]

omit [Fintype W] in
/-- The extension is integral, so the triangle weights can even
belong to an abelian group with torsion. -/
theorem annihilate [Finite W] (ind : Independent G M z ℤ) (h : I → Spot G) (w : I → A)
    (clear : Clear M h) : ¬ Signal z (deposit h w) := by
  let _ := Fintype.ofFinite W
  rintro ⟨bound,i,bad⟩
  let g (t : W) : ℤ := if t = i then 1 else 0
  obtain ⟨f,s,a,b,c,d⟩ := ind (g (z 1)) (g (z 2)) (g (z 3)) (g (z 4))
  have agree (j : W) (nz : deposit h w j ≠ 0) : f j = g j := by
    rcases bound _ nz with rfl|rfl|rfl|rfl
    exacts [a,b,c,d]
  have zero := cancel h w clear s
  rw [Finset.sum_eq_single i] at zero
  · rw [agree _ bad,show g i = 1 from by simp [g],one_smul] at zero
    exact bad zero
  · intro j _ ne
    by_cases hn : deposit h w j = 0
    · rw [hn,smul_zero]
    rw [agree j hn,show g j = 0 from by simp [g,ne],zero_smul]
  simp

omit [Fintype W] in
theorem signal_finish [Finite W] (d : Disk G x z) (ok : Vertex.Proper (holeAt G x) p)
    (one : ∀ i : Fin 5, p (z i) = p (z 0) → i = 0)
    (h : I → Spot (holeAt G x)) (w : I → A)
    (clear : Clear (fun i => p i = p (z 0)) h) (s : Signal z (deposit h w)) :
    Finish G x 2 p :=
  short (A := ℤ) d ok one fun ind => annihilate ind h w clear s

end
end FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
