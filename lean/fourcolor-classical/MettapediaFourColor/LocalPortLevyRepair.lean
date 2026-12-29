import MettapediaFourColor.LocalPortLevyArc
import MettapediaFourColor.LocalPortTernaryNotchTwelve
import MettapediaFourColor.LocalPortTernaryNotchThirteen
import MettapediaFourColor.LocalPortTernaryTwoNine

/-! # One open field suffices for the mutual refusal and the interrupted rim -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
open Straight.Surround Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Plate
open Curvature.Seam (Heavy Tips)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {h p q x y z u v a b c e f j : W}
  [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}

open Wheel Parallel.Ternary Parallel.Ternary.Window
open GeometricWheelIndependentHats (seam)
variable [Fintype W] (sub : s ⊆ Fives G)
  (opening : ∀ x, (spokesIn G s x).Nonempty → ∃ p, Vertex.Proper (Moment.erase G (· = x)) p)

include geo sub opening
theorem elbow_field (disks : MultiDisks geo) (arcs : ArcDisks geo) (site : Elbow R s) :
    ∃ q, Vertex.Proper G q := by
  obtain ⟨p,r,m,o,l,u,first,last⟩ := site
  have num : G.degree p = 5 := (Finset.mem_filter.mp (sub m)).2
  obtain ⟨f,ok⟩ := opening p ⟨_,mem_spokesIn.mpr ⟨l,o.spoke 1⟩⟩
  let e : G.Dart := ⟨(p,r 1),o.spoke 1⟩
  have deg : G.degree e.fst = 0 + 5 := num
  have eq := read_places geo e deg (o.add 1) rfl
  have a : G.degree (petal R e (-(0 : Index 0))) = 5 :=
    (congrArg (fun x => G.degree x) (eq 0)).symm.trans (Finset.mem_filter.mp (sub l)).2
  have b : G.degree (petal R e (-(3 : Index 0))) = 5 :=
    (congrArg (fun x => G.degree x) (eq 3)).symm.trans (Finset.mem_filter.mp (sub u)).2
  have y : G.degree (petal R e (-(1 : Index 0))) = G.degree (r 2) :=
    congrArg (fun x => G.degree x) (eq 1).symm
  have z : G.degree (petal R e (-(2 : Index 0))) = G.degree (r 3) :=
    congrArg (fun x => G.degree x) (eq 2).symm
  have left (h : Inside G s (r 2) (r 1)) :
      G.degree (seam R geo e deg (-(1 : Index 0))) = 5 := by
    refine inner_seam geo sub e deg 1 ?_ (.inl ?_)
    · change G.Adj (petal R e (-(1 : Index 0))) (petal R e (-(0 : Index 0)))
      rw [← eq,← eq]
      exact (o.edge geo.triangular 1).symm
    change Inside G s (petal R e (-(1 : Index 0))) (petal R e (-(0 : Index 0)))
    rw [← eq,← eq]
    exact h
  have right (h : Inside G s (r 3) (r 4)) :
      G.degree (seam R geo e deg (-(3 : Index 0))) = 5 := by
    refine inner_seam geo sub e deg 3 ?_ (.inr ?_)
    · change G.Adj (petal R e (-(3 : Index 0))) (petal R e (-(2 : Index 0)))
      rw [← eq,← eq]
      exact (o.edge geo.triangular 3).symm
    change Inside G s (petal R e (-(2 : Index 0))) (petal R e (-(3 : Index 0)))
    rw [← eq,← eq]
    exact h
  rcases first with c|⟨c,w⟩ <;> rcases last with t|⟨t,v⟩
  · refine opening_window geo disks num o elbow_short_works ?_ ok
    intro i
    fin_cases i
    exacts [.inl rfl,.inr (Finset.mem_filter.mp (sub l)).2,.inr c,.inr t,
      .inr (Finset.mem_filter.mp (sub u)).2]
  · refine restore geo arcs deg runMixed_span ?_ (i := 3) (j := 6)
      ⟨by decide +kernel,by decide,by decide,right v⟩ (.inl elbow_right) ok
    intro i hi
    fin_cases i <;>
      first | exact a | exact y.trans c | exact z.trans t | exact b | exact (hi rfl).elim
  · refine restore geo arcs deg runMirror_span ?_ (i := 1) (j := 1)
      ⟨by decide +kernel,by decide,by decide,left w⟩ (.inl elbow_left) ok
    intro i hi
    fin_cases i <;>
      first | exact a | exact y.trans c | exact z.trans t | exact b | exact (hi rfl).elim
  refine restore geo arcs deg runFive_span ?_ (i := 1) (j := 1)
    ⟨by decide +kernel,by decide,by decide,left w⟩
    (.inr ⟨3,7,⟨by decide +kernel,by decide,by decide,right v⟩,
      by constructor <;> decide +kernel,runFive_exchange⟩) ok
  intro i hi
  fin_cases i <;>
      first | exact a | exact y.trans c | exact z.trans t | exact b | exact (hi rfl).elim

local macro "decideLocal" : tactic => `(tactic| exact of_decide_eq_true rfl)

theorem broken_field (disks : MultiDisks geo) (site : Broken R s) :
    ∃ q, Vertex.Proper G q := by
  obtain ⟨h,n,nz,num,r,o,v⟩ := site
  have five : ∀ {p}, p ∈ s → G.degree p = 5 := fun m => (Finset.mem_filter.mp (sub m)).2
  rcases v with ⟨d,a⟩|⟨d,a⟩
  · rcases d with rfl|rfl
    · obtain ⟨_,ok⟩ := opening _ ⟨_,mem_spokesIn.mpr ⟨a 1 (by decideLocal) (by decideLocal),o.spoke _⟩⟩
      refine opening_window geo disks num o twoRuns_works ?_ ok
      intro i
      fin_cases i <;>
        first | exact .inl rfl | exact .inr (five (a _ (by decideLocal) (by decideLocal)))
    obtain ⟨_,ok⟩ := opening _ ⟨_,mem_spokesIn.mpr ⟨a 1 (by decideLocal) (by decideLocal),o.spoke _⟩⟩
    refine opening_window geo disks num o twoNine_works ?_ ok
    intro i
    fin_cases i <;>
        first | exact .inl rfl | exact .inr (five (a _ (by decideLocal) (by decideLocal)))
  rcases d with rfl|rfl
  · obtain ⟨_,ok⟩ := opening _ ⟨_,mem_spokesIn.mpr ⟨a 1 (by decideLocal),o.spoke _⟩⟩
    refine opening_window geo disks num o notchTwelve_works ?_ ok
    intro i
    fin_cases i <;>
        first | exact .inl rfl | exact .inr (five (a _ (by decideLocal)))
  obtain ⟨_,ok⟩ := opening _ ⟨_,mem_spokesIn.mpr ⟨a 1 (by decideLocal),o.spoke _⟩⟩
  refine opening_window geo disks num o notchThirteen_works ?_ ok
  intro i
  fin_cases i <;>
        first | exact .inl rfl | exact .inr (five (a _ (by decideLocal)))

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
