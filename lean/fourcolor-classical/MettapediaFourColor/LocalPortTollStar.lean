import MettapediaFourColor.LocalPortTollSeven
import MettapediaFourColor.LocalPortTollLine
import MettapediaFourColor.LocalPortTollEuler

/-!
# Excluding the forbidden runs on each small rim
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Dual.Moment Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Port.Wheel.Parallel Plate
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable {k : ℕ} [NeZero k] {l : Fin k → W}

omit [Fintype W] in
theorem position (h : RimAt R x l) (d : k = 5 ∨ k = 6 ∨ k = 7) (large : Touch G x)
    (p : G.degree (l 0) = 5)
    (a : (atEdge G l 0).a ≠ 7) (b : (atEdge G l 0).b ≠ 7) (c : (atEdge G l 0).c ≠ 7)
    (u : (atEdge G l 0).x ≠ 7) (v : (atEdge G l 0).y ≠ 7) (w : (atEdge G l 0).z ≠ 7) :
    False := by
  obtain ⟨y,e,hg⟩ := large
  obtain ⟨i,rfl⟩ := h.covers e
  have high : min (G.degree (l i)) 7 = 7 := by omega
  rcases d with rfl|rfl|rfl
  · fin_cases i
    exacts [(by change min (G.degree (l 0)) 7 = 7 at high; omega),
      a high,b high,c high,u high]
  · fin_cases i
    exacts [(by change min (G.degree (l 0)) 7 = 7 at high; omega),
      a high,b high,c high,v high,u high]
  fin_cases i
  exacts [(by change min (G.degree (l 0)) 7 = 7 at high; omega),
    a high,b high,c high,w high,v high,u high]

variable (geo : WheelGeometricDomain.Data R) (rules : StripRules R)
    (diamond : NoDiamond R) (closed : ¬Supplies R)
include geo rules diamond closed

theorem start (size : G.degree x = k) (low : k ≤ 7) (h : RimAt R x l) :
    (atEdge G l 0).barred ≠ true := by
  intro bad
  simp only [View.barred,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at bad
  rcases bad with ⟨e,((⟨a,b,c,u,v,w⟩|⟨d,a,t⟩)|⟨d,a,b,t⟩)⟩
  · have m := geo.minimum_degree x
    have two : k = 5 ∨ k = 6 ∨ k = 7 := by omega
    have touch : Touch G x := by
      by_cases sm : G.degree x ≤ 6
      · exact rules.cov (raw5 e) (h.spoke 0).symm sm
      by_contra lone
      exact rules.bad x (by omega) lone
        (single_seven (by omega) lone (h.spoke 0) (raw5 e))
    exact position h two touch (raw5 e) a b c u v w
  · change k = 6 at d
    cases d
    apply six geo rules diamond size h (raw5 e) (raw6 a)
    rcases t with p|⟨q,(p|⟨i,p⟩)⟩
    · exact .inl (raw5 p)
    · exact .inr ⟨raw6 q,.inl (raw5 p)⟩
    exact .inr ⟨raw6 q,.inr ⟨raw6 i,raw5 p⟩⟩
  change k = 7 at d
  cases d
  apply seven geo closed size h (raw5 e) (raw6 a) (small b)
  rcases t with ⟨i,j⟩|⟨i,o,j,q⟩
  · exact .inl ⟨raw6 i,raw5 j⟩
  exact .inr ⟨small i,o.imp raw6 raw6,raw6 j,raw5 q⟩

theorem star (size : G.degree x = k) (low : k ≤ 7) (h : RimAt R x l) :
    clear (tags G l) := by
  simp only [clear,List.all_eq_true,List.mem_finRange,true_implies,Bool.not_eq_true']
  intro i
  have t := start geo rules diamond closed size low (h.add i)
  rw [at_add] at t
  exact Bool.eq_false_iff.mpr t

theorem quiet (back : Block (reflect R)) : Quiet R := by
  refine ⟨fun _ _ _ _ => star geo rules diamond closed,?_,?_⟩
  · exact fun _ _ => line geo ⟨rules.short,rules.tip,rules.turn,rules.hook⟩ back
  exact fun _ _ => crown geo closed

theorem contact (sep : Relay.Separate G) (back : Block (reflect R)) : False :=
  inevitable geo (quiet geo rules diamond closed back) rules.balance sep

end

end FourColor.Augment.Local.Straight.Surround.Toll
