import MettapediaFourColor.LocalPortSeamNative

/-!
# Put both shared corners in the same part

On one side the arc between the two leaves passes through the
opposite corner and lies in one bit. If the root differs from its
own first leaf, the other leaves have to agree or the centres fill.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}


def profile (a : Bool) : Fin 6 → F2 := ![code a,1,0,code a,0,1]

theorem shared : ∀ a : Bool, profile a (Bend.pos a 0) = code a ∧
    profile a (Bend.pos a 1) = code a ∧ profile a (Bend.pos (!a) 1) = code (!a) ∧
    profile a (Bend.pos (!a) 2) = code (!a) ∧
    profile a (Bend.pos a 0) ≠ profile a (Bend.pos a 0 + 1) := by decide +kernel

abbrev Test (a : Bool) (w : Word 6) :=
  w (Bend.pos a 0) ≠ w (Bend.pos a 1) → ¬ Fill w → w (Bend.pos (!a) 1) = w (Bend.pos (!a) 2)

private theorem small :
    ∀ a : Bool, ∀ i j k l m n : F2,
      let w : Word 6 := ![(i,code a),(j,1),(k,0),(l,code a),(m,0),(n,1)]
      w 0 ≠ w 1 → w 2 ≠ w 3 → w 3 ≠ w 4 → w 5 ≠ w 0 → Test a w := by
  unfold Test
  decide +kernel

theorem equal (ok : Lift H b p) (e : b ∘ z = profile a)
    (rim : ∀ i, H.Adj (z i) (z (i + 1))) : Test a (p ∘ z) := by
  have lab (i : Fin 6) : p (z i) = ((p (z i)).1,profile a i) :=
    Prod.ext rfl (((bit_eq _).symm.trans (ok.2 _)).trans (congrFun e i))
  have eq : p ∘ z =
      ![((p (z 0)).1,code a),((p (z 1)).1,1),((p (z 2)).1,0),
        ((p (z 3)).1,code a),((p (z 4)).1,0),((p (z 5)).1,1)] := by
    funext j
    fin_cases j <;> exact lab _
  have check := small a (p (z 0)).1 (p (z 1)).1 (p (z 2)).1
    (p (z 3)).1 (p (z 4)).1 (p (z 5)).1
  rw [← eq] at check
  exact check (ok.1 (rim 0)) (ok.1 (rim 2)) (ok.1 (rim 3)) (ok.1 (rim 5))

theorem implies_path (l : Viable H b)
    (forced : ∀ p, Lift H b p → p i = p j) : (graph H b).Reachable i j := by
  obtain ⟨p,h⟩ := l
  by_contra no
  rw [← underlying h] at no
  have v : Lift H b (Vertex.flip H p (ink 2) i) := by
    refine ⟨Vertex.flip_proper h.1,fun j => ?_⟩
    unfold Vertex.flip
    split <;> simp only [same_bit,h.2]
  have bad := forced _ v
  simp only [Vertex.flip,ite_eq_left Reachable.rfl,ite_eq_right no,forced _ h] at bad
  exact (show ∀ u : Ink, u + ink 2 ≠ u by decide +kernel) _ bad

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Overlap
