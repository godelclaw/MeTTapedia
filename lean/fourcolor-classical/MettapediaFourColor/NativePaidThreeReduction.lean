import MettapediaFourColor.NativeCoreThreeStar
import MettapediaFourColor.NativeCoreParity

/-!
# An odd neighbour pays for native three-valent deletion

An odd noncore neighbour becomes even. The deleted three-valent hub was
itself odd; its old slot pays for the possible newly odd other neighbour.
Thus the total odd budget drops by at least one. The same neighbour also
supplies a new low fringe. All accounts use actual native dart degrees.
-/
namespace FourColor.NativePaidThreeReduction

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)

local notation "S" => reduced R d geometry three
local notation "c" => neighbour R d 0
local notation "C" => project R d geometry three c

theorem neighbour_becomes_even (i : Fin 3) (odd : Odd (degree R (neighbour R d i)))
    (v : EulerianDartDeletion.Vertex R (keep R d)) (atNeighbour : v.val = neighbour R d i) :
    ¬ Odd (degree S v) := by
  have near : (rotationPrimalGraph R).Adj (R.vertOf d) (neighbour R d i) :=
    ⟨spoke R d i,spoke_source R d i,rfl⟩
  have balance := degree_loss R d geometry three v
  rw [atNeighbour,ite_eq_left near] at balance
  have parity := Nat.odd_iff.mp odd
  intro result
  have next := Nat.odd_iff.mp result
  omega

theorem paid_budget_pair (i j : Fin 3) (notZero : i ≠ 0) (different : i ≠ j)
    (cover : ∀ k : Fin 3, k = 0 ∨ k = i ∨ k = j)
    (odd : Odd (degree R (neighbour R d i))) :
    (NativeCoreParity.oddOutside S C).card + 1 ≤ (NativeCoreParity.oddOutside R c).card := by
  let move (v : EulerianDartDeletion.Vertex R (keep R d)) : V :=
    if v.val = neighbour R d j then R.vertOf d else v.val
  have count : (NativeCoreParity.oddOutside S C).card ≤
      ((NativeCoreParity.oddOutside R c).erase (neighbour R d i)).card := by
    apply Finset.card_le_card_of_injOn move
    · intro v member
      obtain ⟨away,newOdd⟩ := (Finset.mem_filter.mp member).2
      have oldAway := NativeCoreThreeStar.original_away R d geometry three v away
      by_cases atOther : v.val = neighbour R d j
      · simp only [move,ite_eq_left atOther]
        apply Finset.mem_erase.mpr
        refine ⟨(neighbour_away R d i).symm,?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(neighbour_away R d 0).symm,
          by rw [three]; decide⟩
      · simp only [move,ite_eq_right atOther]
        have notOddNeighbour : v.val ≠ neighbour R d i := by
          intro same
          exact neighbour_becomes_even R d geometry three i odd v same newOdd
        have notNear : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) v.val := by
          rintro ⟨x,source,target⟩
          obtain ⟨k,same⟩ := hub_dart R d geometry three x source
          have value : neighbour R d k = v.val :=
            (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
          rcases cover k with rfl | rfl | rfl
          · exact oldAway value.symm
          · exact notOddNeighbour value.symm
          · exact atOther value.symm
        have balance := degree_loss R d geometry three v
        rw [ite_eq_right notNear,Nat.add_zero] at balance
        exact Finset.mem_erase.mpr ⟨notOddNeighbour,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,oldAway,balance ▸ newOdd⟩⟩
    · intro a _ b _ same
      have aAway := (retained_vertex_iff R d geometry three a.val).mp a.property
      have bAway := (retained_vertex_iff R d geometry three b.val).mp b.property
      by_cases ha : a.val = neighbour R d j
      · by_cases hb : b.val = neighbour R d j
        · exact Subtype.ext (ha.trans hb.symm)
        · simp only [move,ite_eq_left ha,ite_eq_right hb] at same
          exact False.elim (bAway same.symm)
      · by_cases hb : b.val = neighbour R d j
        · simp only [move,ite_eq_right ha,ite_eq_left hb] at same
          exact False.elim (aAway same)
        · simp only [move,ite_eq_right ha,ite_eq_right hb] at same
          exact Subtype.ext same
  have oldMember : neighbour R d i ∈ NativeCoreParity.oddOutside R c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (neighbour_injective R d geometry three).ne notZero,odd⟩
  have erased := Finset.card_erase_add_one oldMember
  omega

theorem paid_budget (odd : ∃ i : Fin 3, i ≠ 0 ∧ Odd (degree R (neighbour R d i))) :
    (NativeCoreParity.oddOutside S C).card + 1 ≤ (NativeCoreParity.oddOutside R c).card := by
  obtain ⟨i,notZero,odd⟩ := odd
  fin_cases i
  · exact False.elim (notZero rfl)
  · exact paid_budget_pair R d geometry three 1 2 (by decide) (by decide)
      (by intro k; fin_cases k <;> simp) odd
  · exact paid_budget_pair R d geometry three 2 1 (by decide) (by decide)
      (by intro k; fin_cases k <;> simp) odd

theorem supplied_low (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (odd : ∃ i : Fin 3, i ≠ 0 ∧ Odd (degree R (neighbour R d i))) :
    ∃ v, (rotationPrimalGraph S).Adj C v ∧ degree S v ≤ 4 := by
  obtain ⟨i,notZero,odd⟩ := odd
  let v := project R d geometry three (neighbour R d i)
  have different : neighbour R d i ≠ c := (neighbour_injective R d geometry three).ne notZero
  have before := upper _ different
  have parity := Nat.odd_iff.mp odd
  have balance := neighbour_degree R d geometry three i
  refine ⟨v,?_,by dsimp only [v]; omega⟩
  apply (induced_adjacency R d geometry three C v).mpr
  rw [NativeCoreThreeStar.core_value,project_value R d geometry three _ (neighbour_away R d i)]
  exact neighbour_adj R d geometry three 0 i (Ne.symm notZero)

theorem reduction
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (lower : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (budget : (NativeCoreCurvature.remoteFive R c).card ≤ 12)
    (odd : ∃ i : Fin 3, i ≠ 0 ∧ Odd (degree R (neighbour R d i))) :
    Geometry S ∧ Fintype.card (S).D + 6 = Fintype.card R.D ∧
      (∀ v, v ≠ C → degree S v ≤ 6) ∧
      (∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v → 5 ≤ degree S v) ∧
      (NativeCoreCurvature.remoteFive S C).card ≤ 12 ∧
      (NativeCoreParity.oddOutside S C).card + 1 ≤ (NativeCoreParity.oddOutside R c).card ∧
      (∃ v, (rotationPrimalGraph S).Adj C v ∧ degree S v ≤ 4) ∧
      (∀ colour : (rotationPrimalGraph S).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v : EulerianDartDeletion.Vertex R (keep R d), full v.val = colour v) :=
  ⟨sphere_reduced R d geometry three,dart_count R d geometry three,
    NativeCoreThreeStar.upper R d geometry three upper,
    NativeCoreThreeStar.remote_minimum R d geometry three lower,
    (NativeCoreThreeStar.remote_fives R d geometry three).trans budget,
    paid_budget R d geometry three odd,supplied_low R d geometry three upper odd,
    reconstruct R d geometry three⟩

end
end FourColor.NativePaidThreeReduction
