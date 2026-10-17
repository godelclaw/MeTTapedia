import Mettapedia.GraphTheory.Kempe.Chain
import Mettapedia.GraphTheory.CycleVertexDeletion
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Strict component growth at a single cross-colour contact

Deleting the unique contact leaves a connected old support. Two different
newly active neighbours, one at each end of the original edge, then join
that support after the actual cross-component switch. Its component has
strictly more edges. In a line graph the two neighbours are original
edges; the statement keeps their identities and the full switched field.

This is an exchange law, not a supply theorem for single contacts in all
colourings. Multiple-contact exchanges need a separate argument.
-/

namespace SimpleGraph.Coloring

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
  {G : SimpleGraph V} (C : G.Coloring α) (a b s : α)
  (X : (C.bicoloredSubgraph a b).ConnectedComponent)
  (Y : (C.bicoloredSubgraph a s).ConnectedComponent)

/-- The old marked support with its unique exchanged edge removed. -/
def survivingSupport (contact : V) : Set V :=
  {v | v ∈ C.kempeComponentSet a b X ∧ v ≠ contact}

/-- A real switch at one contact enlarges the actual marked component.
Connectedness concerns all surviving old edges, not one chosen route.
The two auxiliary edges are local incidence witnesses at the two ends of
the contact, and are distinct genuine old edges of colour `s`. -/
theorem single_contact_component_grows
    (sa : s ≠ a) (sb : s ≠ b) (contact root u v left right : V)
    (contactX : contact ∈ C.kempeComponentSet a b X)
    (contactY : contact ∈ C.kempeComponentSet a s Y)
    (onlyContact : ∀ e, e ∈ C.kempeComponentSet a b X →
      e ∈ C.kempeComponentSet a s Y → e = contact)
    (connected : (G.induce (survivingSupport C a b X contact)).Preconnected)
    (rootX : root ∈ C.kempeComponentSet a b X) (rootNe : root ≠ contact)
    (leftX : left ∈ C.kempeComponentSet a b X) (leftNe : left ≠ contact)
    (rightX : right ∈ C.kempeComponentSet a b X) (rightNe : right ≠ contact)
    (colU : C u = s) (colV : C v = s) (uv : u ≠ v)
    (touchU : G.Adj contact u) (touchV : G.Adj contact v)
    (joinU : G.Adj left u) (joinV : G.Adj right v) :
    ∃ Z : ((C.swapOnKempeComponent a s Y).bicoloredSubgraph a b).ConnectedComponent,
      (∀ e, e ∈ C.kempeComponentSet a b X → e ≠ contact →
        e ∈ (C.swapOnKempeComponent a s Y).kempeComponentSet a b Z) ∧
      u ∈ (C.swapOnKempeComponent a s Y).kempeComponentSet a b Z ∧
      v ∈ (C.swapOnKempeComponent a s Y).kempeComponentSet a b Z ∧
      (C.kempeComponentSet a b X).toFinset.card <
        ((C.swapOnKempeComponent a s Y).kempeComponentSet a b Z).toFinset.card := by
  classical
  let D := C.swapOnKempeComponent a s Y
  have fixed (e : V) (old : e ∈ C.kempeComponentSet a b X) (ne : e ≠ contact) : D e = C e :=
    C.swapOnKempeComponent_apply_of_not_mem (fun h => ne (onlyContact e old h))
  have active (e : V) (old : e ∈ C.kempeComponentSet a b X) (ne : e ≠ contact) :
      e ∈ D.bicoloredSet a b := by
    change D e = a ∨ D e = b
    rw [fixed e old ne]
    exact C.mem_bicoloredSet_of_mem_kempeComponentSet old
  let Z := (D.bicoloredSubgraph a b).connectedComponentMk ⟨root,active root rootX rootNe⟩
  have rootZ : root ∈ D.kempeComponentSet a b Z := D.mem_kempeComponentSet_self _
  have old_in (e : V) (old : e ∈ C.kempeComponentSet a b X) (ne : e ≠ contact) :
      e ∈ D.kempeComponentSet a b Z := by
    obtain ⟨path⟩ := connected (⟨root,rootX,rootNe⟩ : survivingSupport C a b X contact)
      (⟨e,old,ne⟩ : survivingSupport C a b X contact)
    have carry {x y : survivingSupport C a b X contact}
        (p : (G.induce (survivingSupport C a b X contact)).Walk x y) :
        x.val ∈ D.kempeComponentSet a b Z → y.val ∈ D.kempeComponentSet a b Z := by
      induction p with
      | nil => exact id
      | @cons x y z edge p ih =>
        exact fun h => ih (D.mem_kempeComponentSet_of_adj h edge
          (active y.val y.property.1 y.property.2))
    exact carry path rootZ
  have uY : u ∈ C.kempeComponentSet a s Y :=
    C.mem_kempeComponentSet_of_adj contactY touchU (.inr colU)
  have vY : v ∈ C.kempeComponentSet a s Y :=
    C.mem_kempeComponentSet_of_adj contactY touchV (.inr colV)
  have du : D u = a := by
    rw [show D = C.swapOnKempeComponent a s Y from rfl,
      C.swapOnKempeComponent_apply_of_mem uY,colU,Equiv.swap_apply_right]
  have dv : D v = a := by
    rw [show D = C.swapOnKempeComponent a s Y from rfl,
      C.swapOnKempeComponent_apply_of_mem vY,colV,Equiv.swap_apply_right]
  have uZ : u ∈ D.kempeComponentSet a b Z :=
    D.mem_kempeComponentSet_of_adj (old_in left leftX leftNe) joinU (.inl du)
  have vZ : v ∈ D.kempeComponentSet a b Z :=
    D.mem_kempeComponentSet_of_adj (old_in right rightX rightNe) joinV (.inl dv)
  have uNot : u ∉ C.kempeComponentSet a b X := by
    intro h
    rcases C.mem_bicoloredSet_of_mem_kempeComponentSet h with h | h
    · exact sa (colU.symm.trans h)
    · exact sb (colU.symm.trans h)
  have vNot : v ∉ C.kempeComponentSet a b X := by
    intro h
    rcases C.mem_bicoloredSet_of_mem_kempeComponentSet h with h | h
    · exact sa (colV.symm.trans h)
    · exact sb (colV.symm.trans h)
  let old := (C.kempeComponentSet a b X).toFinset
  let new := (D.kempeComponentSet a b Z).toFinset
  have subset : insert v (insert u (old.erase contact)) ⊆ new := by
    intro e he
    simp only [old,new,Finset.mem_insert,Finset.mem_erase,Set.mem_toFinset] at he ⊢
    rcases he with rfl | rfl | ⟨ne,oldMem⟩
    · exact vZ
    · exact uZ
    · exact old_in e oldMem ne
  have count := Finset.card_le_card subset
  have cIn : contact ∈ old := by simpa [old] using contactX
  have uOut : u ∉ old.erase contact := fun h => uNot (by
    simpa [old] using Finset.mem_of_mem_erase h)
  have vOut : v ∉ insert u (old.erase contact) := by
    simp only [Finset.mem_insert,Finset.mem_erase,not_or]
    exact ⟨uv.symm,fun h => vNot (by simpa [old] using h.2)⟩
  rw [Finset.card_insert_of_notMem vOut,Finset.card_insert_of_notMem uOut,
    Finset.card_erase_of_mem cIn] at count
  exact ⟨Z,old_in,uZ,vZ,by change old.card < new.card; omega⟩

omit Y s [DecidableEq V] [DecidableEq α] in
/-- The connectivity needed by the exchange is supplied by an actual
two-factor cycle. It is not a progressing-colouring assumption. -/
theorem surviving_support_preconnected_of_isCycles
    (cycles : (C.bicoloredSubgraph a b).IsCycles)
    (contact left : V) (contactX : contact ∈ C.kempeComponentSet a b X)
    (leftX : left ∈ C.kempeComponentSet a b X) (adjacent : G.Adj contact left) :
    (G.induce (survivingSupport C a b X contact)).Preconnected := by
  classical
  let activeContact : C.bicoloredSet a b := ⟨contact,contactX.choose⟩
  let activeLeft : C.bicoloredSet a b := ⟨left,leftX.choose⟩
  have atContact : activeContact ∈ X.supp := contactX.choose_spec
  have neighbor : ((C.bicoloredSubgraph a b).neighborSet activeContact).Nonempty :=
    ⟨activeLeft,adjacent⟩
  obtain ⟨p,cycle,all⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    atContact neighbor
  have pMem (x : C.bicoloredSet a b) :
      x ∈ p.support ↔ x.val ∈ C.kempeComponentSet a b X := by
    rw [← p.mem_verts_toSubgraph,all]
    constructor
    · intro h; exact ⟨x.property,h⟩
    · rintro ⟨_,h⟩; exact h
  let S := {x : C.bicoloredSet a b | x ∈ p.support ∧ x ≠ activeContact}
  let old := survivingSupport C a b X contact
  let equivalence : S ≃ old :=
    { toFun := fun x => ⟨x.val.val,(pMem x.val).mp x.property.1,by
        intro same; exact x.property.2 (Subtype.ext same)⟩
      invFun := fun x => ⟨⟨x.val,x.property.1.choose⟩,
        (pMem _).mpr x.property.1,by
          intro same; exact x.property.2 (congrArg Subtype.val same)⟩
      left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl }
  let iso : (C.bicoloredSubgraph a b).induce S ≃g G.induce old :=
    { equivalence with map_rel_iff' := by intro x y; rfl }
  exact (cycle.connected_induce_without_base.map iso.toHom equivalence.surjective).preconnected

/-- On a genuine two-factor, the single-contact exchange has strict growth
with no additional connectivity certificate. -/
theorem single_contact_cycle_grows
    (cycles : (C.bicoloredSubgraph a b).IsCycles)
    (sa : s ≠ a) (sb : s ≠ b) (contact root u v left right : V)
    (contactX : contact ∈ C.kempeComponentSet a b X)
    (contactY : contact ∈ C.kempeComponentSet a s Y)
    (onlyContact : ∀ e, e ∈ C.kempeComponentSet a b X →
      e ∈ C.kempeComponentSet a s Y → e = contact)
    (rootX : root ∈ C.kempeComponentSet a b X) (rootNe : root ≠ contact)
    (leftX : left ∈ C.kempeComponentSet a b X) (leftNe : left ≠ contact)
    (rightX : right ∈ C.kempeComponentSet a b X) (rightNe : right ≠ contact)
    (adjacent : G.Adj contact left)
    (colU : C u = s) (colV : C v = s) (uv : u ≠ v)
    (touchU : G.Adj contact u) (touchV : G.Adj contact v)
    (joinU : G.Adj left u) (joinV : G.Adj right v) :
    ∃ Z : ((C.swapOnKempeComponent a s Y).bicoloredSubgraph a b).ConnectedComponent,
      (∀ e, e ∈ C.kempeComponentSet a b X → e ≠ contact →
        e ∈ (C.swapOnKempeComponent a s Y).kempeComponentSet a b Z) ∧
      u ∈ (C.swapOnKempeComponent a s Y).kempeComponentSet a b Z ∧
      v ∈ (C.swapOnKempeComponent a s Y).kempeComponentSet a b Z ∧
      (C.kempeComponentSet a b X).toFinset.card <
        ((C.swapOnKempeComponent a s Y).kempeComponentSet a b Z).toFinset.card := by
  exact C.single_contact_component_grows a b s X Y sa sb contact root u v left right
    contactX contactY onlyContact
    (C.surviving_support_preconnected_of_isCycles a b X cycles contact left contactX leftX adjacent)
    rootX rootNe leftX leftNe rightX rightNe colU colV uv touchU touchV joinU joinV

end
end SimpleGraph.Coloring
