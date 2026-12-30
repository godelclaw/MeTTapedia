import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceSlice
import Mettapedia.Combinatorics.WitnessRigidity.PercentDensity

/-!
# Localizing a partner test to the two crosses through its anchor
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace
open scoped Classical

noncomputable section


variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B}
variable {u v : J → I} {r : ℕ} {t : ℝ}

/-- Both coordinates can be paired with the opposite anchor coordinate. -/
def around (E : A → B → Prop) (a : A) (b : B) (i : A) (j : B) :=
  E i j ∧ E a j ∧ E i b

theorem around.cross (h : E (p x) (s x)) (hc : Cross E p s x y) :
    Cross (around E (p x) (s x)) p s x y :=
  ⟨⟨hc.1,hc.1,h⟩,hc.2,h,hc.2⟩

theorem around.sound (h : Sound edge L R E) (a : A) (b : B) :
    Sound edge L R (around E a b) :=
  ⟨fun _ _ he => h.realizable he.1,by
    rintro i j z ⟨k,hk⟩ ⟨l,hl⟩
    exact h.legal ⟨k,hk.1⟩ ⟨l,hl.1⟩⟩

theorem around.guard [Fintype J] (h : Guard L R E u v r) (a : A) (b : B) :
    Guard L R (around E a b) u v r :=
  ⟨fun _ _ he => h.left he.1,fun _ _ he => h.right he.1,fun _ _ he => h.empty he.1⟩

def neighbors (E : A → B → Prop) (p : Bits I → A) (s : Bits I → B)
    (w : Bits I → ℝ) (x : Bits I) := keep w (Cross E p s x)

variable {D : I → I → Prop}

theorem localized (h : Slice D L R E p s w)
    (hs : Sound edge L R (around E (p x) (s x))) :
    Slice edge L R (around E (p x) (s x)) p s (neighbors E p s w x) where
  toSound := hs
  pos := keep_pos h.pos _
  active _ hy := ⟨h.active _ (kept hy).1,(kept hy).2⟩
  follow _ hy := h.follow _ (kept hy).1

theorem around.sum [Fintype I] (h : Slice D L R E p s w) (hx : w x ≠ 0) :
    (∑ y, if Partners E p s w x y then w y else 0) =
      ∑ y, if Partners (around E (p x) (s x)) p s (neighbors E p s w x) x y
        then neighbors E p s w x y else 0 := by
  apply sum_congr rfl
  intro y _
  by_cases hy : w y = 0
  · simp [neighbors,keep,hy]
  by_cases hc : Cross E p s x y
  · have hh := around.cross (h.active _ hx) hc
    simp [Partners,hc,hh,neighbors,keep]
  simp [Partners,hc,neighbors,keep]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
