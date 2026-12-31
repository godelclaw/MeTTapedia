import MettapediaFourColor.LocalPortPrismOpen

/-!
# Sending an opening along prescribed spokes

Number from any starting neighbour. At degree five send to that
neighbour, at six to it or the next, at seven away from it. At
eight one opening can be made from an arbitrary punctured field.
No previous opening is required.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
open SimpleGraphDartRotation Moment
variable {R : Data H} {x : W}

abbrev goal (n : ℕ) (i : Fin n) :=
  (n = 5 → i.val = 0) ∧ (n = 6 → i.val < 2) ∧ (n = 7 → i.val ≠ 0)

variable [DecidableEq W]

omit [NeZero n] in
theorem Moves.reindex {T U : Fin n → Prop} (d : Fin n)
    (out : Moves H x (fun i => z (i + d)) p U)
    (fit : ∀ i, U i → T (i + d)) : Moves H x z p T := by
  obtain ⟨q,path,good,alt⟩ := out
  refine ⟨q,path,good,alt.imp_right ?_⟩
  rintro ⟨i,u,defect⟩
  exact ⟨i + d,fit _ u,defect⟩

variable [Finite W]

def LocalCuts (H : SimpleGraph W) (R : Data H) (x : W) (n : ℕ) [NeZero n] :=
  ∀ y : Fin n → W, RimAt R x y → PlanarCuts (erase H (· = x)) y

private theorem reach5 : ∀ i : Fin 5, 4 ≤ i.val → goal 5 (i+1) := by decide +kernel
private theorem reach6 : ∀ i : Fin 6, 4 ≤ i.val → goal 6 (i+2) := by decide +kernel
private theorem reach7 : ∀ i : Fin 7, i.val < 6 → goal 7 (i+1) := by decide +kernel
private theorem reach8 : ∀ i : Fin 8, i.val < 8 → goal 8 (i+0) := by decide +kernel

theorem dispatch (rim : RimAt R x z) (cuts : LocalCuts H R x n)
    (ok : Vertex.Proper (erase H (· = x)) p) (lo : 5 ≤ n) (hi : n ≤ 8) :
    Moves H x z p (goal n) := by
  have cut (d : Fin n) := cuts _ (rim.add d)
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 by omega) with rfl|rfl|rfl|rfl
  · exact Moves.reindex 1 (short (rim.add _) (cut 1) ok
      (by decide) (by decide)) reach5
  · exact Moves.reindex 2 (short (rim.add _) (cut 2) ok
      (by decide) (by decide)) reach6
  · exact Moves.reindex 1 (weighted (rim.add _) (cut 1) ok (k := 6)
      (by decide) (by decide) (by decide)) reach7
  exact Moves.reindex 0 (weighted (rim.add _) (cut 0) ok (k := 8)
    (by decide) (by decide) (by decide)) reach8

end
end FourColor.Augment.Local.Port.Dual.Prism
