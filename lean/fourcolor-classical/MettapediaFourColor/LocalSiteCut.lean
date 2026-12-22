import MettapediaFourColor.LocalSiteBelt

/-!
# Size and parity of an unavoidable set of matching exchanges

When all bypasses fail the possible marks are precisely a cut.
Each mark joins the same two complementary components. Restoring
any one mark connects the original ends. Both shores have odd size.
Cyclic five-edge connectivity gives at least five choices of mark.
-/
namespace FourColor.Augment.Local.Belt
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CyclicThreeCutConnectedSides
open GoertzelV24SimpleGraphTaitBridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V} {x y i j : V}

theorem sub : marks G F ≤ F := by
  rintro i j ⟨_,p⟩
  exact p.mark.1

theorem keep : G \ F ≤ G \ marks G F :=
  fun _ _ h => ⟨h.1,fun t => h.2 (sub t)⟩

def shore (G F : SimpleGraph V) (x : V) := (G \ marks G F).Reachable x

section
variable [Finite V]

theorem cut (p : Partner G F H x y) (stop : ¬shore G F x y) (e : G.Adj i j) :
    Site G F i j ↔ ¬ (shore G F x i ↔ shore G F x j) := by
  let _ := Fintype.ofFinite V
  constructor
  · rintro ⟨_,q⟩ h
    obtain ⟨_,a|a⟩ := p.link (fun t => stop (t.mono keep)) q
    · exact stop ((h.mp (a.1.mono keep)).trans (a.2.mono keep).symm)
    exact stop ((h.mpr (a.1.mono keep)).trans (a.2.mono keep).symm)
  intro h
  by_contra n
  have t : (G \ marks G F).Reachable i j :=
    (show (G \ marks G F).Adj i j from ⟨e,n⟩).reachable
  exact h ⟨fun k => k.trans t,fun k => k.trans t.symm⟩

/-- Deleting any proper subset of the marks leaves a bypass.
The witnessing path crosses just the one restored edge. -/
theorem restore (p : Partner G F H x y) (stop : ¬shore G F x y)
    (u : Site G F i j) {B : SimpleGraph V} (b : B ≤ marks G F)
    (e : ¬ B.Adj i j) : (G \ B).Reachable x y := by
  let _ := Fintype.ofFinite V
  have lift : G \ F ≤ G \ B := fun _ _ h => ⟨h.1,fun t => h.2 (sub (b t))⟩
  obtain ⟨_,q⟩ := u
  have r : (G \ B).Reachable i j := (show (G \ B).Adj i j from ⟨q.edge,e⟩).reachable
  obtain ⟨_,a|a⟩ := p.link (fun t => stop (t.mono keep)) q
  · exact ((a.1.mono lift).trans r).trans (a.2.mono lift).symm
  exact ((a.1.mono lift).trans r.symm).trans (a.2.mono lift).symm

end

variable [Fintype V]

theorem odd (p : Partner G F H x y) (stop : ¬shore G F x y) :
    weight (shore G F x) = 1 ∧ weight (fun i => ¬shore G F x i) = 1 := by
  have s (i j) (a : shore G F x i) (h : (G \ F).Adj i j) :
      shore G F x j := a.trans (keep h).reachable
  have t : shore G F x x := .refl _
  have f := p.weight_iff (shore G F x) s
  have b := p.weight_iff (fun i => ¬shore G F x i) (fun i j n e k => n (s j i k e.symm))
  simp only [t,stop,ite_true,ite_false,not_true_eq_false,not_false_eq_true,
    add_zero,zero_add] at f b
  exact ⟨f,b⟩

omit [Fintype V] in
theorem arm (p : Partner G F H x y) (e : G.Adj x i) (n : y ≠ i) :
    (G \ marks G F).Adj x i := keep (p.off_arm e n.symm)

variable [DecidableRel G.Adj]

theorem forks (g : Geometry G) (p : Partner G F H x y) (stop : ¬shore G F x y) :
    Fork G (shore G F x) ∧ Fork G (fun i => ¬shore G F x i) := by
  obtain ⟨a,b,ea,eb,ya,yb,ab⟩ := arms g p.edge
  obtain ⟨c,d,ec,ed,xc,xd,cd⟩ := arms g p.edge.symm
  exact ⟨⟨x,a,b,.refl _,(arm p ea ya).reachable,(arm p eb yb).reachable,ea,eb,ab⟩,
    ⟨y,c,d,stop,fun t => stop (t.trans (arm p.rev ec xc).symm.reachable),
      fun t => stop (t.trans (arm p.rev ed xd).symm.reachable),ec,ed,cd⟩⟩

theorem five (g : Geometry G) (cyclic : CyclicallyFiveEdgeConnected G)
    (p : Partner G F H x y) (stop : ¬shore G F x y) :
    5 ≤ size (marks G F) := by
  classical
  let S := shore G F x
  let E := Finset.univ.filter (EdgeCrossesVertexSide G S)
  have bd (e) : e ∈ E ↔ EdgeCrossesVertexSide G S e := by simp [E]
  have sub : E.image Subtype.val ⊆ (marks G F).edgeFinset := by
    intro e t
    obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp t
    obtain ⟨a,b,m,n,s,z⟩ := (bd i).mp u
    have r := sym2_eq_mk_of_mem_of_mem_of_ne m n (fun k => z (k ▸ s))
    have edge : G.Adj a b := (mem_edgeSet _).mp (r ▸ i.2)
    rw [r,mem_edgeFinset]
    exact (cut p stop edge).mpr fun h => z (h.mp s)
  have n : E.card ≤ size (marks G F) := by
    have t := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at t
    unfold size
    convert t using 2
  apply le_trans _ n
  by_contra! h
  have le : E.card ≤ 4 := by omega
  obtain ⟨a,b⟩ := forks g p stop
  exact (cyclicallyFiveEdgeConnected_iff_noCyclicEdgeCutOfSizeAtMostFour.mp cyclic)
    ⟨⟨E,S,bd,le,a.cycle g le (fun e => (bd e).mpr),
      b.cycle g le (fun e m => (bd e).mpr ((edgeCrossesVertexSide_compl G S e).mp m))⟩,le⟩

end
end FourColor.Augment.Local.Belt
