import MettapediaFourColor.CoreFourFoldRemote
import MettapediaFourColor.NativeCoreCurvature

/-!
# Actual dart degrees remote from a folded core

All erased incidences lie at the merged core or its two remaining rim
neighbours. A vertex remote in the actual output therefore retains exactly
its original dart degree, even when the output has parallel edges.
-/
namespace FourColor.NativeCoreFourFold

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : EulerianSphere.degree R ((R).vertOf d) = 4)
  (minimum : ∀ v, 4 ≤ EulerianSphere.degree R v) (legal : LegalPair R d)

local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "c" => neighbour R d 0

theorem remaining_rim :
    (rotationPrimalGraph S).Adj (q c) (q (neighbour R d 1)) ∧
    (rotationPrimalGraph S).Adj (q c) (q (neighbour R d 3)) := by
  constructor
  · apply edge_preserved_away R d geometry four minimum legal
      (neighbour_away R d 0) (neighbour_away R d 1)
    exact (show (rotationPrimalGraph R).Adj (neighbour R d 1) c from
      ⟨rim R d 1,(R).vert_rho _,back_source R d geometry four 1⟩).symm
  · apply edge_preserved_away R d geometry four minimum legal
      (neighbour_away R d 0) (neighbour_away R d 3)
    exact ⟨rim R d 0,(R).vert_rho _,back_source R d geometry four 0⟩

theorem remote_degree (v : FoldVertex R d) (away : v ≠ q c)
    (remote : ¬ (rotationPrimalGraph S).Adj (q c) v) :
    EulerianSphere.degree S v = EulerianSphere.degree R v.val := by
  have different : v.val ≠ c := by
    intro same
    apply away
    apply Subtype.ext
    exact same.trans (label_first R d).symm
  have fibre (u : V) : label R d u = v.val ↔ u = v.val := by
    constructor
    · intro same
      rcases equal_labels R d (same.trans (label_retained R d v).symm) with equal | ⟨_,hit⟩
      · exact equal
      · have core := (label_eq_first_iff R d v.val).mpr hit
        rw [label_retained R d v] at core
        exact (different core).elim
    · rintro rfl
      exact label_retained R d v
  have notOne : label R d (neighbour R d 1) ≠ v.val := by
    intro same
    have equal : q (neighbour R d 1) = v := Subtype.ext same
    exact remote (equal ▸ (remaining_rim R d geometry four minimum legal).1)
  have notThree : label R d (neighbour R d 3) ≠ v.val := by
    intro same
    have equal : q (neighbour R d 3) = v := Subtype.ext same
    exact remote (equal ▸ (remaining_rim R d geometry four minimum legal).2)
  have erased : ((removed R d).filter fun x => label R d ((R).vertOf x) = v.val).card = 0 := by
    rw [erased_degree R d geometry four minimum]
    simp [different.symm,notOne,notThree]
  have total : (Finset.univ.filter fun x : R.D => label R d ((R).vertOf x) = v.val).card =
      EulerianSphere.degree R v.val := by
    change _ = ((R).dartsAt v.val).card
    apply congrArg Finset.card
    ext x
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,fibre]
  have balance := folded_degree_balance R d geometry four minimum legal v
  rw [erased,total,Nat.add_zero] at balance
  exact balance

theorem remote_origin (v : FoldVertex R d) (away : v ≠ q c)
    (remote : ¬ (rotationPrimalGraph S).Adj (q c) v) :
    v.val ≠ c ∧ ¬ (rotationPrimalGraph R).Adj c v.val := by
  have fixed : q v.val = v := Subtype.ext (label_retained R d v)
  have away' : q v.val ≠ q c := by simpa only [fixed] using away
  have remote' : ¬ (rotationPrimalGraph S).Adj (q c) (q v.val) := by
    simpa only [fixed] using remote
  exact CoreRemoteQuotient.remote_original (rotationPrimalGraph R) q c
    (rotationPrimalGraph S) (CoreFourFoldRemote.primal_map R d geometry four minimum legal)
    away' remote'

theorem remote_minimum
    (lower : ∀ u, u ≠ c → ¬ (rotationPrimalGraph R).Adj c u →
      5 ≤ EulerianSphere.degree R u) :
    ∀ v, v ≠ q c → ¬ (rotationPrimalGraph S).Adj (q c) v →
      5 ≤ EulerianSphere.degree S v := by
  intro v away remote
  obtain ⟨different,notAdjacent⟩ := remote_origin R d geometry four minimum legal v away remote
  rw [remote_degree R d geometry four minimum legal v away remote]
  exact lower v.val different notAdjacent

theorem remote_fives : (NativeCoreCurvature.remoteFive S (q c)).card ≤
    (NativeCoreCurvature.remoteFive R c).card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro v member
    obtain ⟨away,remote,five⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨different,notAdjacent⟩ := remote_origin R d geometry four minimum legal v away remote
    have count := remote_degree R d geometry four minimum legal v away remote
    rw [five] at count
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,notAdjacent,count.symm⟩
  · intro a _ b _ same
    exact Subtype.ext same

theorem preserves_and_supplies
    (lower : ∀ u, u ≠ c → ¬ (rotationPrimalGraph R).Adj c u →
      5 ≤ EulerianSphere.degree R u)
    (few : (NativeCoreCurvature.remoteFive R c).card ≤ 5) :
    Geometry S ∧
    Fintype.card (S).D + 12 = Fintype.card R.D ∧
    (∀ v, v ≠ q c → ¬ (rotationPrimalGraph S).Adj (q c) v →
      5 ≤ EulerianSphere.degree S v) ∧
    (NativeCoreCurvature.remoteFive S (q c)).card ≤ 5 ∧
    (∃ v, (rotationPrimalGraph S).Adj (q c) v ∧ EulerianSphere.degree S v ≤ 4) ∧
    (∀ C : (rotationPrimalGraph S).Coloring (Fin 4),
      ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
        ∀ v, v ≠ (R).vertOf d → full v = C (q v)) := by
  have sphere := sphere_reduced R d geometry four minimum legal
  have lower' := remote_minimum R d geometry four minimum legal lower
  have few' := (remote_fives R d geometry four minimum legal).trans few
  exact ⟨sphere,reduced_dart_count R d geometry four minimum legal,lower',few',
    NativeCoreCurvature.supplied_low S (q c) sphere lower' few',
    FourFoldFourColouring.reconstruct R d geometry four minimum legal⟩

end
end FourColor.NativeCoreFourFold
