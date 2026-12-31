import MettapediaFourColor.LocalPortPrismRoute

/-!
# Where an opening can leave a region

Rotate the target around a vertex. Each internal neighbour can
block only as many rotations as there are target positions.
The test for an exit uses the geometry alone.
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

def offers (n : ℕ) := Finset.univ.filter (goal n)

theorem sizes : (offers 5).card = 1 ∧ (offers 6).card = 2 ∧
    (offers 7).card = 6 ∧ (offers 8).card = 8 := by decide +kernel

variable [DecidableRel H.Adj] {s : Finset W}

def neighbours (H : SimpleGraph W) [DecidableRel H.Adj] (s : Finset W) (x : W) :=
  s.filter (H.Adj x)

theorem gate (rim : RimAt R x z)
    (room : (offers n).card * (neighbours H s x).card < n) :
    ∃ d : Fin n, ∀ i, goal n i → z (i+d) ∉ s := by
  classical
  let hit (i : Fin n) := Finset.univ.filter fun d => z (i+d) ∈ neighbours H s x
  have cap (i) : (hit i).card ≤ (neighbours H s x).card := by
    refine Finset.card_le_card_of_injOn (fun d => z (i+d))
      (fun a h => (Finset.mem_filter.mp h).2) ?_
    exact fun _ _ _ _ e => add_left_cancel (rim.dist e)
  by_contra! none
  have covered : (Finset.univ : Finset (Fin n)) ⊆ (offers n).biUnion hit := by
    intro d _
    obtain ⟨i,valid,held⟩ := none d
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨held,rim.spoke _⟩⟩⟩
  apply (not_le_of_gt room)
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ _ := Finset.card_le_card covered
    _ ≤ ∑ i ∈ offers n, (hit i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ offers n, (neighbours H s x).card :=
      Finset.sum_le_sum (fun i _ => cap i)
    _ = _ := by simp

variable [DecidableEq W] [Finite W]

theorem outward (rim : RimAt R x z) (cuts : LocalCuts H R x n)
    (lo : 5 ≤ n) (hi : n ≤ 8) (room : (offers n).card * (neighbours H s x).card < n)
    (ok : Vertex.Proper (erase H (· = x)) p) :
    ∃ q, Rounds (erase H (· = x)) 2 p q ∧
      ((∃ a : Ink, Vertex.Proper H (Function.update q x a)) ∨
        ∃ y ∉ s, H.Adj x y ∧ Moment.Defect H x y (Function.update q x (q y))) := by
  obtain ⟨d,free⟩ := gate rim room
  obtain ⟨q,path,_,e⟩ := dispatch (rim.add d) cuts ok lo hi
  refine ⟨q,path,e.imp_right ?_⟩
  rintro ⟨i,v,u⟩
  exact ⟨_,free _ v,rim.spoke _,u⟩

end
end FourColor.Augment.Local.Port.Dual.Prism
