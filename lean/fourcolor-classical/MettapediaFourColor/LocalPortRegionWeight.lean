import MettapediaFourColor.LocalPortRegionFence

/-!
# Four tests on a triangulated sphere

Count how many labels change on each edge. At a failed opening
at least two distinct labels agree along the edge and distinguish
the opposite corners. They each contribute twice on the other
four sides, in addition to the changes already on the opened edge.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace FourTests

variable {α : Type} {P : Fin 4 → α → Ink} {u v z w : α}

def delta (a b : Ink) : ℕ := if a = b then 0 else 1

def width (P : Fin 4 → α → Ink) (u v : α) : ℕ :=
  ∑ r, delta (P r u) (P r v)

def exceptions (P : Fin 4 → α → Ink) (u v z w : α) :=
  Finset.univ.filter fun r => P r u = P r v ∧ P r z ≠ P r w

theorem flip (P : Fin 4 → α → Ink) (u v : α) : width P u v = width P v u := by
  simp only [width,delta,eq_comm]

theorem cost (P : Fin 4 → α → Ink) (u v z w : α) :
    width P u v + (exceptions P u v z w).card ≤ 4 ∧
    2 * width P u v + 2 * (exceptions P u v z w).card ≤
      width P u z + width P v z + (width P u w + width P v w) := by
  have count : (exceptions P u v z w).card =
      ∑ r, if P r u = P r v ∧ P r z ≠ P r w then 1 else 0 := by
    simp [exceptions]
  rw [count]
  constructor
  · have eq : (4 : ℕ) = ∑ _ : Fin 4, (1 : ℕ) := by simp
    apply le_trans (b := ∑ _ : Fin 4, (1 : ℕ)) _ (le_of_eq eq.symm)
    rw [width,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    by_cases h : P r u = P r v
    · by_cases f : P r z = P r w <;> simp [delta,h,f]
    simp [delta,h]
  simp only [width,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  generalize P r u = a, P r v = b, P r z = c, P r w = d
  by_cases e : a = b
  · subst b
    simp only [delta,ite_true,true_and]
    by_cases h : c = d
    · simp [h]
    by_cases f : a = c
    · subst c
      simp [h]
    simp [f,h]
  have tri (c : Ink) : 1 ≤ delta a c + delta b c := by
    by_cases h : a = c
    · subst c
      simp [delta,Ne.symm e]
    simp [delta,h]
  have h := tri c
  have i := tri d
  rw [ite_eq_right (fun r => e r.1),show delta a b = 1 by simp [delta,e]]
  omega

variable {R : Fin 4 → Face D → Ink}

def Locked (D : Data K) (R : Fin 4 → Face D → Ink) :=
  ∀ d : K.Dart, 2 ≤ (exceptions R (left D d) (outer D d)
    (corner D d.fst d.snd d.adj) (corner D d.snd d.fst d.adj.symm)).card

include sphere g in
theorem locked (tests : ∀ r, Demand D (R r))
    (all : ∀ i j, K.Adj i j → ∃ F H, Partner K F H i j)
    (fail : ¬ ∃ M, Local.Full K M ∧ ∀ r, Hits D M (R r)) :
    Locked D R := by
  intro d
  obtain ⟨F,H,t⟩ := all _ _ d.adj
  have gap (M : SimpleGraph V) (m : Local.Full K M) : ∃ r, Flat D M (R r) := by
    by_contra! h
    exact fail ⟨M,m,fun r => hits_iff.mpr (h r)⟩
  obtain ⟨a,u⟩ := gap F t.first
  obtain ⟨b,v⟩ := gap H t.second
  have ne : a ≠ b := by
    rintro rfl
    exact (either sphere g t (tests a)).elim (fun k => hits_iff.mp k u)
      (fun k => hits_iff.mp k v)
  have f := missed sphere g t (tests a) u
  have h := missed sphere g t.symm (tests b) v
  apply Finset.one_lt_card.mpr
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩,
    b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ne⟩

end FourTests

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
