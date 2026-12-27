import MettapediaFourColor.LocalPortHaloDisk

/-!
# Charging independent choices on one disk

A unit in the size score is one vertex. A unit in the second score
is one incident triangle on the sphere. All charges are multiplied
by four. The local inequalities only involve the five neighbours
of X, the five neighbours of R and the cycle around the pole.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

open Place
variable {w : Place I → ℕ}

def Picks (s : Equiv.Perm I) (w : Place I → ℕ) :=
  ∀ ⦃a b⦄, Step s a b → w a + w b ≤ 1

def center : Place I → ℕ
  | .x _ | .r _ | .pole => 1
  | _ => 0

theorem standard (s : Equiv.Perm I) : Picks s center := by
  intro a b e
  cases e <;> simp [center]

/-- The parameter selects degree (true) or cardinality (false). -/
def faceCharge (d : Bool) (s : Equiv.Perm I) (w : Place I → ℕ) (i : I) :=
  (if d then 14 else 2) * (w (u i) + w (u (s i))) +
  (if d then 6 else 2) * (w (y i) + w (y (s i)) + w (q i)) +
  (if d then 20 else 4) * w (x i)

def backCharge (d : Bool) (s : Equiv.Perm I) (w : Place I → ℕ) (i : I) :=
  (if d then 12 else 0) * w (y (s i)) +
  (if d then 9 else 1) * (w (q i) + w (q (s i))) +
  (if d then 8 else 2) * (w (c i) + w (c (s i))) +
  (if d then 20 else 4) * w (r (s i))

theorem Picks.front (h : Picks s w) (i : I) (d : Bool) :
    faceCharge d s w i ≤ (if d then 20 else 4) := by
  have a := h (.ux i)
  have b := h (.vx i)
  have f := h (.xy i)
  have g := h (.xz i)
  have k := h (.xq i)
  have e := h (.uu i)
  have l := h (.uy i)
  have m := h (.uy (s i))
  have p := h (.yq i)
  have v := h (.zq i)
  by_cases hit : w (x i) = 0 <;> by_cases endQ : w (q i) = 0 <;>
    cases d <;> simp only [faceCharge, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem Picks.back (h : Picks s w) (i : I) (d : Bool) :
    backCharge d s w i ≤ (if d then 20 else 4) := by
  have a := h (.yr (s i))
  have b := h (.qt i)
  have f := h (.qr (s i))
  have g := h (.tc i)
  have k := h (.rc (s i))
  have e := h (.cc i)
  have l := h (.yq (s i))
  have m := h (.zq i)
  have p := h (.qc i)
  have v := h (.qc (s i))
  by_cases hit : w (r (s i)) = 0 <;> by_cases endY : w (y (s i)) = 0 <;>
    cases d <;> simp only [backCharge, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem Picks.tight_back (h : Picks s w) (i : I) (d : Bool)
    (sat : backCharge d s w i = (if d then 20 else 4))
    (off : w (c i) = 0) (next : w (c (s i)) = 0) : w (r (s i)) = 1 := by
  have a := h (.yr (s i))
  have b := h (.qt i)
  have f := h (.qr (s i))
  have l := h (.yq (s i))
  have m := h (.zq i)
  cases d <;> simp only [backCharge, Bool.false_eq_true, ite_false, ite_true] at sat <;> omega

theorem Picks.tight_front (h : Picks s w) (i : I) (d : Bool)
    (sat : faceCharge d s w i = (if d then 20 else 4))
    (prev : w (r i) = 1) (next : w (r (s i)) = 1) : w (x i) = 1 := by
  have a := h (.ux i)
  have b := h (.uu i)
  have f := h (.yr i)
  have g := h (.yr (s i))
  have k := h (.qr i)
  cases d <;> simp only [faceCharge, Bool.false_eq_true, ite_false, ite_true] at sat <;> omega

theorem Picks.tight_pair (h : Picks s w) (i : I) (d : Bool)
    (sat : backCharge d s w i = (if d then 20 else 4))
    (miss : w (r (s i)) = 0) : d = true ∧ w (y (s i)) = 1 := by
  have a := h (.yr (s i))
  have b := h (.qt i)
  have f := h (.qr (s i))
  have e := h (.cc i)
  have p := h (.qc i)
  have v := h (.qc (s i))
  cases d <;> simp only [backCharge, Bool.false_eq_true, ite_false, ite_true] at sat ⊢
  · by_cases z : w (c i) = 0 <;> omega
  · refine ⟨trivial,?_⟩
    by_cases z : w (c i) = 0 <;> by_cases k : w (c (s i)) = 0 <;> omega

theorem Picks.tight_cycle (h : Picks s w) (i : I) (d : Bool)
    (front : faceCharge d s w i = (if d then 20 else 4))
    (back : ∀ j, backCharge d s w j = (if d then 20 else 4)) : w (c i) = 0 := by
  by_contra miss
  have e := h (.rc i)
  have f := h (.tc i)
  have v := h.tight_pair i d (back i) (by omega)
  obtain ⟨j,rfl⟩ := s.surjective i
  have u := h.tight_pair j d (back j) (by omega)
  have a := h (.xy (s j))
  have b := h (.uy (s j))
  have p := h (.uy (s (s j)))
  have l := h (.yq (s j))
  rw [v.1] at front
  simp only [faceCharge,ite_true] at front
  omega
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
