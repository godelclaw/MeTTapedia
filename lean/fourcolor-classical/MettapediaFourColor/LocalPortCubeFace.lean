import MettapediaFourColor.LocalPortExchangeStagger
import MettapediaFourColor.LocalPortContourDisk

/-!
# Reading the changes of three edge names on a triangle
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

/-- The nonzero difference on an edge is its name. -/
def name (p : W → Ink) (x y : W) := p x + p y

/-- On a proper triangle the old and new names are permutations of
the three nonzero colours. A change at all three edges is a three-cycle. -/
def Turns (H : SimpleGraph W) (p q : W → Ink) :=
  ∃ x y z, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x ∧
    name p x y ≠ name q x y ∧ name p y z ≠ name q y z ∧ name p z x ≠ name q z x

def diff (p q : W → Ink) (x : W) := p x + q x

def pulse (a x y : Ink) : F2 := if x + y = a then 1 else 0

def flag (p q : W → Ink) (a : Ink) (x y : W) :=
  pulse a (diff p q x) (diff p q y)

theorem diff_eq {i j : W} : diff p q i = diff p q j ↔ name p i j = name q i j :=
  (show ∀ x y v w : Ink, x + v = y + w ↔ x + y = v + w by decide +kernel) _ _ _ _

theorem repeated (small : ¬ Turns H p q) {i j k : W}
    (ij : H.Adj i j) (jk : H.Adj j k) (ki : H.Adj k i) :
    diff p q i = diff p q j ∨ diff p q j = diff p q k ∨ diff p q k = diff p q i := by
  by_contra! h
  exact small ⟨i,j,k,ij,jk,ki,mt diff_eq.mpr h.1,mt diff_eq.mpr h.2.1,mt diff_eq.mpr h.2.2⟩

/-- Any symmetric test of the two discrepancies, vanishing on the
diagonal, integrates on a disk with no turns. -/
theorem read (disk : Contour.Integrates H) (small : ¬ Turns H p q)
    (test : Ink → Ink → F2) (comm : ∀ i j, test i j = test j i)
    (diag : ∀ i, test i i = 0) :
    ∃ b : W → F2, ∀ ⦃i j⦄, H.Adj i j → b i + b j = test (diff p q i) (diff p q j) := by
  refine disk _ (fun _ _ => comm _ _) ?_
  intro x y z xy yz zx
  have two : ∀ i : F2, i+i = 0 := by decide +kernel
  change test _ _ + (test _ _ + test _ _) = 0
  rcases repeated small xy yz zx with h|h|h
  · rw [h,diag,comm _ (diff p q z),two,zero_add]
  · rw [h,diag,zero_add,comm _ (diff p q z),two]
  · rw [h,diag,add_zero,comm _ (diff p q y),two]

def Marks (H : SimpleGraph W) (p q : W → Ink) (a : Ink) (b : W → F2) :=
  ∀ ⦃i j⦄, H.Adj i j → b i + b j = flag p q a i j

theorem marked (disk : Contour.Integrates H) (small : ¬ Turns H p q)
    {a : Ink} (nz : a ≠ 0) : ∃ b, Marks H p q a b := by
  exact read disk small (pulse a) (by intro i j; unfold pulse; rw [add_comm]) (fun i =>
    (show ∀ a i : Ink, a ≠ 0 → pulse a i i = 0 by unfold pulse; decide +kernel) a i nz)

theorem flags {a : Ink} {i j : W} :
    flag p q a i j = (if name p i j + name q i j = a then 1 else 0) := by
  unfold flag pulse diff name
  rw [add_add_add_comm]

theorem Marks.along {a : Ink} {b : W → F2} (m : Marks H p q a b)
    (ok : Vertex.Proper H q) {i j : W} (path : (chains H p a).Reachable i j) : b i = b j := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail h e ih =>
    refine ih.trans ?_
    have t := m e.1
    rw [flags,show name p _ _ = a from e.2] at t
    exact (show ∀ x y : F2, ∀ a r s : Ink, r ≠ s →
        x+y = (if a+(r+s) = a then 1 else 0) → x = y by decide +kernel)
      _ _ _ _ _ (ok e.1) t

end
end FourColor.Augment.Local.Port.Vertex.Cube
