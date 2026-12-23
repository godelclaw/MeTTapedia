import MettapediaFourColor.LocalPortWindowTest

/-!
# Exact joint counts at a shared end

There are six fillings with a specified end unique and two with
both ends unique. Two windows therefore give 36 choices for one
opening and four choices for both, out of 100 phase pairs.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Ten
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {s : Ten.Site → Fin k}
  {i j l : Ten.Site} {w v : Word 5} {t : Ten.Phase} {e : Ten.Palette}

namespace PlanarCuts
open Pentagon
variable {S : Bool → Ten.Site → Fin k}

namespace Windows

def atFirst (i : Bool) : Ten.Site := if i then 4 else 0
def atLast (i : Bool) : Ten.Site := if i then 0 else 4

private theorem first_count : (Finset.univ.filter (Tests atFirst)).card = 36 := by
  decide +kernel

private theorem both_count :
    (Finset.univ.filter fun c => Tests atFirst c ∧ Tests atLast c).card = 4 := by
  decide +kernel

private theorem same {X : Type} (s : Finset X) (p : X → Prop) {a b : DecidablePred p} :
    (@Finset.filter X p a s).card = (@Finset.filter X p b s).card := by
  cases Subsingleton.elim a b
  rfl

attribute [local instance] Classical.propDecidable
variable [Fintype W] (b : Windows H p z S)
include b

theorem first (spans : Spans S) {x : Fin k} (atSite : ∀ i, S i (atFirst i) = x)
    (P : (W → Ink) → Prop) (fits : ∀ q ∈ sector H p z S, P q ↔ Cycle.freeAt (q ∘ z) x) :
    ∃ n : ℕ, 0 < n ∧ (sector H p z S).card = 100 * n ∧
      ((sector H p z S).filter P).card = 36 * n := by
  obtain ⟨E,frame⟩ := b.frame (.refl : Vertex.Route H p p)
  let u := fun _ : Bool => (0 : Phase)
  refine ⟨_,b.positive frame u,by simpa using b.size frame u,?_⟩
  have t := b.tally frame P (Tests atFirst)
    (fun q h => (fits q h).trans (b.test frame spans _ atSite h)) u
  refine t.trans (congrArg (· * _) ?_)
  convert first_count using 1
  apply congrArg Finset.card
  ext
  simp

theorem both (spans : Spans S) {x y : Fin k}
    (atX : ∀ i, S i (atFirst i) = x) (atY : ∀ i, S i (atLast i) = y)
    (P Q : (W → Ink) → Prop) (fits : ∀ q ∈ sector H p z S, P q ↔ Cycle.freeAt (q ∘ z) x)
    (other : ∀ q ∈ sector H p z S, Q q ↔ Cycle.freeAt (q ∘ z) y) :
    ∃ n : ℕ, 0 < n ∧ (sector H p z S).card = 100 * n ∧
      ((sector H p z S).filter fun q => P q ∧ Q q).card = 4 * n := by
  obtain ⟨E,frame⟩ := b.frame (.refl : Vertex.Route H p p)
  let u := fun _ : Bool => (0 : Phase)
  refine ⟨_,b.positive frame u,by simpa using b.size frame u,?_⟩
  have t := b.tally frame (fun q => P q ∧ Q q) (fun c => Tests atFirst c ∧ Tests atLast c)
    (fun q h => and_congr ((fits q h).trans (b.test frame spans _ atX h))
      ((other q h).trans (b.test frame spans _ atY h))) u
  refine (same _ _).trans (t.trans (congrArg (· * _) ?_))
  convert both_count using 1
  apply congrArg Finset.card
  ext
  simp

end Windows
end PlanarCuts


end
end FourColor.Augment.Local.Port.Dual
