import MettapediaFourColor.AnnularCollarInduction
import MettapediaFourColor.AnnularCollarLongNative
import MettapediaFourColor.AnnularCollarRotation
import MettapediaFourColor.BinaryBoundaryAnnulus
import MettapediaFourColor.QuotientDartFieldLift

/-!
# One complete binary field commutes with every collar reduction

The earlier rows are literal observations. The odd penultimate vertices
have the new pole colour, and the even vertices have the new free-port
colours. Thus the explicitly constructed fields at lengths differing by
two are compatible with the actual quotient and its native guards.
-/

namespace FourColor.BinaryCollarHistory

open SimpleGraph CappedAnnulus BinaryBoundaryAnnulus
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev A := CoupledCapTemplates.collapsed
private theorem collapsed_size : CoupledCapTemplates.collapsed.size = 9 := rfl
variable (b : Fin 8 → Color) (binary : ∀ j, Binary (b j))

theorem commutes (n : ℕ) (v : AnnularCollar.Short A n)
    (outside : v ∉ rightActive AnnularCollar.active A n) :
    terminalField b binary (n+2) (AnnularCollar.toLong A n v) =
      terminalField b binary n (rightProject AnnularCollar.projection A n v) := by
  rcases v with (v | v) | ⟨i,c⟩
  · rfl
  · rw [← AnnularCollar.ofPlace_position v] at outside ⊢
    generalize AnnularCollar.position v = p at *
    change terminalField b binary (n+2) (AnnularCollar.longTail A n (AnnularCollar.ofPlace p)) = _
    rw [AnnularCollar.longTail_place]
    cases p with
    | root =>
      change rightValue b (n+2) 0 = rightValue b n 0
      simp [rightValue,phase_add_two]
    | tip j =>
      have active : AnnularCollar.tip j ∈ AnnularCollar.active := by
        change 1 ≤ j.val+1 ∧ j.val+1 < 25
        have := j.isLt
        omega
      exact (outside active).elim
    | petal c =>
      have active : AnnularCollar.petal c ∈ AnnularCollar.active := by
        change 1 ≤ 9+c.val ∧ 9+c.val < 25
        have := c.isLt
        omega
      exact (outside active).elim
    | outer c =>
      change rowValue b (n+1) c =
        rightValue b n (AnnularCollar.collapse true (AnnularCollar.outer c))
      fin_cases c <;>
        simp [rowValue,columnPhase,AnnularCollar.collapse,AnnularCollar.cluster,
          AnnularCollar.outer,rightValue,portIndex,freeIndex,phase_succ]
      all_goals simp [collapsed_size]
  · rfl

/-- The prescribed compatible witness is supplied, in addition to the
independent every-colouring collar law. No membership hypothesis is input. -/
theorem supplied (n : ℕ) :
    ∃ full : (AnnularCollar.Band A (n+2)).Coloring Color,
      ∀ v : AnnularCollar.Short A n, v ∉ rightActive AnnularCollar.active A n →
        full (AnnularCollar.toLong A n v) =
          terminalField b binary n (rightProject AnnularCollar.projection A n v) :=
  ⟨terminalField b binary (n+2),commutes b binary n⟩

def nativeField (n : ℕ) : AnnularCollar.clusterData.RightDart A n → Color :=
  fun d => terminalField b binary n
    (rightProject AnnularCollar.projection A n d.val.fst)

theorem nativeField_proper (n : ℕ) :
    (AnnularCollar.clusterData.rightCarrier A n).GraphColoring (nativeField b binary n) :=
  QuotientDartFieldLift.through_iso (CappedAnnulus.rotation A AnnularCollar.certified n)
    (CappedAnnulus.triangular A AnnularCollar.certified n)
    (SingleClusterQuotient.quotient (AnnularCollar.clusterData.rightCluster A n))
    (AnnularCollar.clusterData.rightQuotientIso A n)
    (rightProject AnnularCollar.projection A n)
    (AnnularCollar.clusterData.right_quotient_observation A n) (terminalField b binary n)

/-- The same compatibility read on the original long annulus. -/
theorem long_commutes (n : ℕ) (v : AnnularCollar.Long A n)
    (outside : AnnularCollar.fromLong A n v ∉ rightActive AnnularCollar.active A n) :
    terminalField b binary (n+2) v =
      terminalField b binary n (AnnularCollar.waveProject A n v) := by
  have kept := commutes b binary n (AnnularCollar.fromLong A n v) outside
  simpa only [AnnularCollar.long_roundtrip,AnnularCollar.waveProject,Function.comp_apply] using kept

def longNativeField (n : ℕ) : AnnularCollar.LongDart A n → Color :=
  AnnularCollar.longNativeField A n (terminalField b binary n)

theorem longNativeField_proper (n : ℕ) :
    (AnnularCollar.longCarrier A n).GraphColoring (longNativeField b binary n) :=
  AnnularCollar.longNativeField_proper A n (terminalField b binary n)

end
end FourColor.BinaryCollarHistory
