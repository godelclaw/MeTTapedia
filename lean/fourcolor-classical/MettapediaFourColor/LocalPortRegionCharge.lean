import MettapediaFourColor.LocalPortRegionPoles

/-!
# An exact test on the dual regions

Join faces across the matching edges. An isolated face counts as
a region. A second disjoint matching exists exactly when every
region contains evenly many odd faces.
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

def seams (D : Data K) (M : SimpleGraph V) : SimpleGraph (Face D) where
  Adj u v := u ≠ v ∧ ∃ d : K.Dart, M.Adj d.fst d.snd ∧ left D d = u ∧ left D d.symm = v
  symm := by
    constructor
    rintro u v ⟨ne,d,e,rfl,rfl⟩
    exact ⟨ne.symm,d.symm,e.symm,rfl,rfl⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def defects (D : Data K) (M : SimpleGraph V) (u : Face D) :=
  (oddFaces D).filter ((seams D M).Reachable u)

def Clean (D : Data K) (M : SimpleGraph V) :=
  ∀ u, Even (defects D M u).card

variable {u v : Face D}

theorem across (d : K.Dart) (q : M.Adj d.fst d.snd) :
    (seams D M).Reachable (left D d) (left D d.symm) := by
  by_cases eq : left D d = left D d.symm
  · rw [eq]
  exact (show (seams D M).Adj _ _ from ⟨eq,d,q,rfl,rfl⟩).reachable

theorem Flat.constant (s : Flat D M p) (e : (seams D M).Reachable u v) : p u = p v := by
  rw [reachable_iff_reflTransGen] at e
  induction e with
  | refl => rfl
  | tail _ a ih =>
    refine ih.trans ?_
    obtain ⟨_,d,t,rfl,rfl⟩ := a
    exact s d t

def tag (D : Data K) (M : SimpleGraph V) (u v : Face D) : Ink :=
  if (seams D M).Reachable u v then (0,1) else 0

theorem tag_flat (u : Face D) : Flat D M (tag D M u) := by
  intro d q
  have t := across (D := D) d q
  have e : (seams D M).Reachable u (left D d) ↔ (seams D M).Reachable u (left D d.symm) :=
    ⟨fun h => h.trans t,fun h => h.trans t.symm⟩
  simp only [tag,e]

theorem count_bit (n : ℕ) : Even n ↔ n • ((0,1) : Ink) = 0 := by
  rcases Nat.even_or_odd n with e|e
  · obtain ⟨k,rfl⟩ := e
    simp
  obtain ⟨k,rfl⟩ := e
  simp [two_mul]

theorem tag_sum (u : Face D) :
    Even (defects D M u).card ↔ (∑ f ∈ oddFaces D, tag D M u f) = 0 := by
  rw [count_bit,← Finset.sum_const,defects,Finset.sum_filter]
  rfl

theorem test_clean : Tested D M ↔ Clean D M := by
  constructor
  · exact fun t u => (tag_sum u).mpr (t _ (tag_flat u))
  intro even p s
  let R := seams D M
  rw [← Finset.sum_fiberwise (oddFaces D) (base R) p]
  apply Finset.sum_eq_zero
  intro u _
  by_cases fix : base R u = u
  · have eq : (oddFaces D).filter (fun v => base R v = u) = defects D M u := by
      ext v
      simp only [defects,Finset.mem_filter]
      apply and_congr_right
      intro _
      exact ⟨fun h => h ▸ (to_base R v).symm,fun h => (same_base h).symm.trans fix⟩
    rw [eq]
    have same : (∑ v ∈ defects D M u, p v) = ∑ _ ∈ defects D M u, p u :=
      Finset.sum_congr rfl fun v h => (s.constant (Finset.mem_filter.mp h).2).symm
    rw [same,Finset.sum_const]
    obtain ⟨k,t⟩ := even u
    rw [t]
    simp
  apply Finset.sum_eq_zero
  intro v h
  have e := (Finset.mem_filter.mp h).2
  exact (fix (by rw [← e]; exact (same_base (to_base R v)).symm)).elim

include sphere g in
theorem clean_iff (m : Local.Full K M) : Clean D M ↔ Ready K M :=
  test_clean.symm.trans (test_iff sphere g m)

include sphere g in
theorem position (t : Partner K M H x y) (u : Face D) :
    Even (defects D M u).card ↔
      ((seams D M).Reachable u (corner D x y t.edge) ↔
       (seams D M).Reachable u (corner D y x t.edge.symm)) := by
  rw [tag_sum,poles sphere g t (tag_flat u),ink_zero]
  unfold tag
  have bit_eq (a b : Prop) [Decidable a] [Decidable b] :
      ((if a then ((0,1) : Ink) else 0) = (if b then ((0,1) : Ink) else 0)) ↔ (a ↔ b) := by
    by_cases h : a <;> by_cases k : b <;> simp [h,k,Prod.ext_iff]
  exact bit_eq _ _

include sphere g in
theorem connection (t : Partner K M H x y) :
    Ready K M ↔ (seams D M).Reachable (corner D x y t.edge) (corner D y x t.edge.symm) := by
  rw [← clean_iff sphere g t.first]
  constructor
  · intro test
    exact ((position sphere g t _).mp (test _)).mp (.refl _)
  exact fun r u => (position sphere g t u).mpr ⟨fun h => h.trans r,fun h => h.trans r.symm⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
