import MettapediaFourColor.LocalExchangeCore
import Mettapedia.GraphTheory.FourColor.RootedCutSaturation

/-!
# A geometric exchange across a cut

A fork consists of two incident edges in a shore. In a cyclically
five-edge-connected cubic graph a cut between two forks costs at
least five edges. If at most two of these were alternating and they
can be paid for by a single exposure, changing the signs on the shore
makes strict progress in the lexicographic order.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24CyclicThreeCutConnectedSides RootedCutSaturation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p q : V → F2}
  {X : Finset V} {S : V → Prop}

def Fork (G : SimpleGraph V) (S : V → Prop) : Prop :=
  ∃ x y z, S x ∧ S y ∧ S z ∧ G.Adj x y ∧ G.Adj x z ∧ y ≠ z

theorem Fork.cycle [DecidableEq V] [DecidableRel G.Adj] (h : Fork G S)
    (g : Geometry G) {E : Finset G.edgeSet} (l : E.card ≤ 4)
    (cut : ∀ a, EdgeCrossesVertexSide G S a → a ∈ E) : HasCycleOnSide G S := by
  obtain ⟨x,y,z,a,b,c,xy,xz,n⟩ := h
  let T := inducedReachableSide G S x a
  have t := induce_inducedReachableSide_connected (G := G) S x a
  have count : 3 ≤ Fintype.card {i // T i} := by
    let A : {i // T i} := ⟨x,a,.rfl⟩
    let B : {i // T i} := ⟨y,b,Adj.reachable (G := G.induce {v | S v}) xy⟩
    let C : {i // T i} := ⟨z,c,Adj.reachable (G := G.induce {v | S v}) xz⟩
    have d : A ≠ B := fun i => xy.ne (congrArg Subtype.val i)
    have e : A ≠ C := fun i => xz.ne (congrArg Subtype.val i)
    have f : B ≠ C := fun i => n (congrArg Subtype.val i)
    simpa [d,e,f] using Finset.card_le_univ ({A,B,C} : Finset {i // T i})
  have hit (d : CrossingSideDart G T) : (⟨d.1.edge,d.1.edge_mem⟩ : G.edgeSet) ∈ E :=
    cut _ (edgeCrossesVertexSide_of_inducedReachableSide S x a _
      ⟨d.1.fst,d.1.snd,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _,d.2⟩)
  rcases hasCycleOnSide_or_card_le_two_mul_exception_add_removed_sub_two
      T (fun _ => False) (by simp) (fun i _ _ =>
        (degree_instance_independent i _ _).trans (g.cubic i)) t E hit with h|h
  · obtain ⟨u,i,w,j,k⟩ := h
    exact ⟨u,i.choose,w,j,fun v m => (k v m).choose⟩
  simp only [Finset.filter_false, Finset.card_empty,mul_zero,zero_add] at h
  omega

private def carrier (M : SimpleGraph V) := M.edgeFinset

private theorem incidence {i j : V} {M : SimpleGraph V} :
    s(i,j) ∈ carrier M ↔ M.Adj i j := mem_edgeFinset

theorem price_cut [DecidableRel G.Adj] (g : Geometry G)
    (five : CyclicallyFiveEdgeConnected G)
    (a : Fork G (fun x => p x ≠ q x)) (b : Fork G (fun x => ¬p x ≠ q x)) :
    5 ≤ released G p q + released G q p := by
  classical
  by_contra! h
  let : Fintype G.edgeSet := SimpleGraph.fintypeEdgeSet G
  let S := fun x => p x ≠ q x
  let E := Finset.univ.filter (EdgeCrossesVertexSide G S)
  have cut (e) : e ∈ E ↔ EdgeCrossesVertexSide G S e := by simp [E]
  let A := carrier (req G p \ req G q)
  let B := carrier (req G q \ req G p)
  have sub : E.image Subtype.val ⊆ A ∪ B := by
    intro e m
    obtain ⟨i,f,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨x,y,u,v,s,t⟩ := (cut i).mp f
    have r := sym2_eq_mk_of_mem_of_mem_of_ne u v (fun k => t (k ▸ s))
    have edge : G.Adj x y := (mem_edgeSet _).mp (r ▸ i.2)
    have ne : p x ≠ q x := s
    have eq : p y = q y := Classical.byContradiction t
    rw [r,Finset.mem_union]
    by_cases w : p x = p y
    · exact .inl (incidence.mpr ⟨⟨edge,w⟩,fun e => ne (w.trans (eq.trans e.2.symm))⟩)
    have bit : ∀ a b c : F2, a ≠ b → a ≠ c → b = c := by decide +kernel
    exact .inr (incidence.mpr ⟨⟨edge,(bit _ _ _ ne w).trans eq⟩,fun e => w e.2⟩)
  have l : E.card ≤ 4 := by
    have k := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at k
    exact (k.trans (Finset.card_union_le _ _)).trans (Nat.le_of_lt_succ h)
  exact (cyclicallyFiveEdgeConnected_iff_noCyclicEdgeCutOfSizeAtMostFour.mp five)
    ⟨⟨E,S,cut,l,a.cycle g l (fun e => (cut e).mpr),
      b.cycle g l (fun e m => (cut e).mpr ((edgeCrossesVertexSide_compl G S e).mp m))⟩,l⟩

theorem Supported.bound (l : Supported G p q X) (h : Good G q) :
    released G q p ≤ X.card := by
  classical
  have pick (i : V) : ∃ t, ∀ j, (req G q).Adj i j → j = t := by
    by_cases f : Free (req G q) i
    · exact ⟨i,fun j e => (f j e).elim⟩
    obtain ⟨t,a⟩ := not_forall_not.mp f
    exact ⟨t,fun _ e => h.unique e a⟩
  choose t ht using pick
  unfold released size
  refine le_trans (b := (X.image fun i => s(i,t i)).card) (Finset.card_le_card ?_)
    Finset.card_image_le
  rintro ⟨i,j⟩ e
  have m := incidence.mp e
  rcases l i j m.1 m.2 with a|a
  · exact Finset.mem_image.mpr ⟨i,a,by rw [ht i j m.1]⟩
  exact Finset.mem_image.mpr ⟨j,a,by rw [ht j i m.1.symm, Sym2.eq_swap]⟩

theorem Supported.fork [DecidableRel G.Adj]
    (l : Supported G p q X) (s : Good G p) (h : Good G q) (e : Together G p X)
    (g : Geometry G) (five : CyclicallyFiveEdgeConnected G)
    (small : X.card ≤ 2)
    (a : Fork G (fun x => p x ≠ q x)) (b : Fork G (fun x => ¬p x ≠ q x)) :
    Better G p q := by
  apply l.better s h e
  have i := price_cut g five a b
  have z := delta (req G p) (req G q)
  have k := l.bound h
  unfold released at i k
  omega

end
end FourColor.Augment.Local
