import MettapediaFourColor.LocalPortBarrierPack
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# Tutte's obstruction lifted to the ambient graph

Only the complement of the deleted set needs a perfect matching.
The cut estimate uses its actual components in the original coordinates.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)

abbrev outside (K : SimpleGraph V) (W : Finset V) :=
  K.induce {v | v ∉ W}

def Covered (K : SimpleGraph V) (W : Finset V) :=
  ∃ M : (outside K W).Subgraph, M.IsPerfectMatching

private theorem surplus {X : Type} [Finite X] (G : SimpleGraph X) (u : Set X)
    (even : Even (Nat.card X)) (bad : G.IsTutteViolator u) :
    u.ncard + 2 ≤ Nat.card ((⊤ : G.Subgraph).deleteVerts u).coe.ConnectedComponent := by
  let R := ((⊤ : G.Subgraph).deleteVerts u).coe
  have p := odd_ncard_oddComponents R
  change Odd R.oddComponents.ncard ↔
    Odd (Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts) at p
  have count : Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts = (uᶜ).ncard := by
    rw [Subgraph.deleteVerts_verts,Subgraph.verts_top,Nat.card_coe_set_eq]
    congr 1
    ext x
    exact and_iff_right (Set.mem_univ _)
  rw [count,Nat.odd_iff,Nat.odd_iff] at p
  have c := Set.ncard_add_ncard_compl u
  rw [Nat.even_iff] at even
  change u.ncard < R.oddComponents.ncard at bad
  exact le_trans (show u.ncard + 2 ≤ R.oddComponents.ncard by omega)
    R.oddComponents.ncard_le_card

omit [DecidableRel K.Adj] in
theorem obstruction (G : SimpleGraph {v : V // v ∉ W}) (sub : outside K W ≤ G)
    (even : Even (Fintype.card V)) (evenW : Even W.card)
    (bad : ¬∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ S ⊆ Wᶜ, ∃ (I : Type) (_ : Fintype I) (f : I → Finset V),
      S.card + 2 ≤ Fintype.card I ∧
      Finset.univ.biUnion f = (W ∪ S)ᶜ ∧ (∀ i, (f i).Nonempty) ∧
      (∀ i j, i ≠ j → Apart K (f i) (f j) ∧
        ∀ x y : {v : V // v ∉ W}, x.val ∈ f i → y.val ∈ f j → ¬ G.Adj x y) := by
  classical
  let X := {v : V // v ∉ W}
  obtain ⟨u,viol⟩ := not_forall.mp (mt (SimpleGraph.tutte (G := G)).mpr bad)
  let H := (⊤ : G.Subgraph).deleteVerts u
  let R := H.coe
  let v : H.verts → V := fun a => a.val.val
  have inj : Function.Injective v := fun _ _ e =>
    Subtype.ext (Subtype.ext e)
  let S := u.toFinset.image (fun a : X => a.val)
  let f := fun i : R.ConnectedComponent => i.supp.toFinset.image v
  let : Fintype R.ConnectedComponent := Fintype.ofFinite _
  refine ⟨S,?_,R.ConnectedComponent,‹Fintype R.ConnectedComponent›,f,?_,?_,?_,?_⟩
  · intro x h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_compl.mpr a.property
  · have even' : Even (Nat.card X) := by
      change Even (Nat.card (↥((W : Set V)ᶜ)))
      rw [Nat.card_coe_set_eq,Nat.even_iff]
      have h := Set.ncard_add_ncard_compl (W : Set V)
      rw [Set.ncard_coe_finset,Nat.card_eq_fintype_card] at h
      rw [Nat.even_iff] at even evenW
      omega
    have cnt : S.card = u.ncard := by
      unfold S
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_eq_toFinset_card' _).symm
    rw [cnt,← Nat.card_eq_fintype_card]
    exact surplus G u even' (not_not.mp viol)
  · ext a
    rw [Finset.mem_biUnion,Finset.mem_compl,Finset.mem_union]
    constructor
    · rintro ⟨i,_,h⟩
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
      rintro (m|m)
      · exact b.val.property m
      obtain ⟨t,p,e⟩ := Finset.mem_image.mp m
      have tEq : t = b.val := Subtype.ext e
      exact b.property.2 (tEq ▸ Set.mem_toFinset.mp p)
    · intro h
      let t : X := ⟨a,fun e => h (.inl e)⟩
      have good : t ∉ u := fun m =>
        h (.inr (Finset.mem_image.mpr ⟨t,Set.mem_toFinset.mpr m,rfl⟩))
      let b : H.verts := ⟨t,Set.mem_univ _,good⟩
      exact ⟨R.connectedComponentMk b,Finset.mem_univ _,
        Finset.mem_image.mpr ⟨b,Set.mem_toFinset.mpr rfl,rfl⟩⟩
  · intro i
    obtain ⟨b,h⟩ := i.nonempty_supp
    exact ⟨v b,Finset.mem_image.mpr ⟨b,Set.mem_toFinset.mpr h,rfl⟩⟩
  intro i j ij
  have no {a b : H.verts} (p : a ∈ i.supp.toFinset)
      (q : b ∈ j.supp.toFinset) (eq : R.connectedComponentMk a = R.connectedComponentMk b) :
      False := by
    have h : R.connectedComponentMk a = i := (i.mem_supp_iff a).mp (Set.mem_toFinset.mp p)
    have k : R.connectedComponentMk b = j := (j.mem_supp_iff b).mp (Set.mem_toFinset.mp q)
    exact ij (h.symm.trans (eq.trans k))
  have apart (x y : X) (p : x.val ∈ f i) (q : y.val ∈ f j) (adj : G.Adj x y) : False := by
    obtain ⟨a,h,e⟩ := Finset.mem_image.mp p
    obtain ⟨b,k,d⟩ := Finset.mem_image.mp q
    have ex : a.val = x := Subtype.ext e
    have ey : b.val = y := Subtype.ext d
    have ab : R.Adj a b := Subgraph.deleteVerts_adj.mpr
      ⟨a.property.1,a.property.2,b.property.1,b.property.2,ex.symm ▸ ey.symm ▸ adj⟩
    exact no h k (ConnectedComponent.connectedComponentMk_eq_of_adj ab)
  refine ⟨⟨?_,?_⟩,apart⟩
  · apply Finset.disjoint_left.mpr
    intro x h k
    obtain ⟨a,p,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨b,q,e⟩ := Finset.mem_image.mp k
    exact no p q (congrArg _ (inj e).symm)
  intro x y h k edge
  obtain ⟨a,p,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨b,q,rfl⟩ := Finset.mem_image.mp k
  have ab : R.Adj a b := Subgraph.deleteVerts_adj.mpr
    ⟨a.property.1,a.property.2,b.property.1,b.property.2,
      sub (show (outside K W).Adj a.val b.val from edge)⟩
  exact no p q (ConnectedComponent.connectedComponentMk_eq_of_adj ab)

include g in
theorem tutte_bound (internal : CubicDualInternallySixConnected K)
    (even : Even (Fintype.card V)) (evenW : Even W.card)
    (large : 6 ≤ W.card)
    (width : cost K W ≤ 8) (bad : ¬ Covered K W) :
    ∃ B ⊆ Wᶜ, 3 * Fintype.card V + 18 ≤ 2 * cost K B + 3 * W.card + 2 * cost K W := by
  obtain ⟨S,_,I,inst,f,many,all,ne,sep⟩ := obstruction (outside K W) le_rfl even evenW bad
  exact barrier_bound g internal large width many all ne (fun i j e => (sep i j e).1)

include g in
theorem tutte_cut (internal : CubicDualInternallySixConnected K)
    (even : Even (Fintype.card V)) (eight : W.card = 8)
    (width : cost K W ≤ 8) (bad : ¬ Covered K W) :
    ∃ B ⊆ Wᶜ, 3 * Fintype.card V ≤ 2 * cost K B + 22 := by
  obtain ⟨B,h,t⟩ := tutte_bound g internal even (by rw [eight]; decide) (by omega) width bad
  exact ⟨B,h,by omega⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
