import MettapediaFourColor.LocalPortTernaryRunFive

/-!
# A triangle of interior colours restricts the allowed starting words
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

open EvenWheelBoundaryReading

/-- Three interior vertices make a triangle. Each must avoid all
the boundary colours on its list, with one common choice of the
triangle colours. The lists may overlap. -/
def TriangleStart (l r s : List (Fin (k+1))) (w : Word (k+1)) :=
  ∃ a b c : Ink, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
    (∀ i ∈ l, w i ≠ a) ∧ (∀ i ∈ r, w i ≠ b) ∧ (∀ i ∈ s, w i ≠ c)

def misses (l : List (Fin (k+1))) (a : Ink) :=
  allOf k l fun i => away k (mark i a)

def signedTriangle (l r s : List (Fin (k+1))) :=
  someOf palette fun a => someOf (Parallel.next a a) fun b =>
    someOf (Parallel.next a b) fun c => misses l a &&& misses r b &&& misses s c

variable {l r s : List (Fin (k+1))} {w : Word (k+1)}

omit [NeZero k] in
theorem TriangleStart.rename (good : TriangleStart l r s w) (f : Ink → Ink)
    (inj : Function.Injective f) : TriangleStart l r s (f ∘ w) := by
  obtain ⟨a,b,c,ab,ca,cb,L,R,S⟩ := good
  exact ⟨f a,f b,f c,mt (@inj a b) ab,mt (@inj c a) ca,mt (@inj c b) cb,
    fun i m => mt (@inj _ _) (L i m),fun i m => mt (@inj _ _) (R i m),
    fun i m => mt (@inj _ _) (S i m)⟩

theorem starting_word (hw : Fixed.Anchored w) (ok : Proper w) :
    Seen (signedTriangle l r s) w ↔ TriangleStart l r s w := by
  simp only [signedTriangle,seen_some,Parallel.next,List.mem_filter,decide_eq_true_eq,
    contains,true_and,seen_and,misses,seen_all,seen_away,seen_mark hw ok]
  unfold TriangleStart
  constructor
  · rintro ⟨a,b,⟨ba,_⟩,c,⟨ca,cb⟩,⟨L,R⟩,S⟩
    exact ⟨a,b,c,ba.symm,ca,cb,L,R,S⟩
  rintro ⟨a,b,c,ab,ca,cb,L,R,S⟩
  exact ⟨a,b,⟨ab.symm,ab.symm⟩,c,⟨ca,cb⟩,⟨L,R⟩,S⟩

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
