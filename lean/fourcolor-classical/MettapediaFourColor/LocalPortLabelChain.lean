import MettapediaFourColor.LocalPortLabelDisks
import MettapediaFourColor.LocalPortRingRigid

/-!
# Reading the exposed boundary of a run of triangles

At each unpinned vertex exclude zero and the difference d read by
its pin. On an edge of equal lists it suffices to alternate one bit.
Choose a coordinate in which d is nonzero and read that coordinate
at the common endpoint. Consecutive contacts use opposite ends of
the middle side. No orientation or basepoint is supplied.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {V U : Type} {G : SimpleGraph V} {H A : V → Prop}
  {l r : V → U} {p : U → Ink} {i j k : V} {a b c : U}

def allowed (d : Ink) : Finset Ink :=
  if d = (1,0) then {(0,1),(1,1)} else if d = (0,1) then {(1,0),(1,1)} else {(1,0),(0,1)}

def bit (d x : Ink) : F2 := if d.1 = 0 then x.2 else x.1

def chooseName (d : Ink) (x : F2) : Ink :=
  if d = (1,0) then (x,1) else if d = (0,1) then (1,x) else
    if x = 0 then (0,1) else (1,0)

theorem choices : ∀ d : Ink, d ≠ 0 →
    (allowed d).card = 2 ∧ (∀ x, chooseName d x ∈ allowed d) ∧
    ∀ x ∈ allowed d, x ≠ 0 ∧ x ≠ d := by decide +kernel

theorem flip_bit : ∀ d x y : Ink, d ≠ 0 → x + y = d → bit d x ≠ bit d y := by decide +kernel

theorem same_ban : ∀ d e : Ink, d ≠ 0 → e ≠ 0 → allowed d = allowed e → d = e :=
  by decide +kernel

theorem split_name : ∀ d : Ink, ∀ x y, x ≠ y → chooseName d x ≠ chooseName d y :=
  by decide +kernel

def EndAt (l r : V → U) (i : V) (a : U) := l i = a ∨ r i = a

def loose (A H : V → Prop) (i : V) := ¬ A i ∧ ¬ H i

structure Chain (G : SimpleGraph V) (A H : V → Prop) (l r : V → U) : Prop where
  free : ∀ ⦃i j⦄, G.Adj i j → A i → ¬ A j
  away : ∀ ⦃i⦄, H i → ¬ A i
  neighbours : ∀ ⦃i j⦄, H i → H j → G.Adj i j → Touch H l r i j
  label : ∀ i, loose A H i → ∃ k, H k ∧ Side l r k (l i) (r i)
  agrees : ∀ ⦃i j⦄, loose A H i → H j → G.Adj i j → Side l r j (l i) (r i)
  meets : ∀ ⦃i j⦄, loose A H i → loose A H j → G.Adj i j →
    ∃! a, EndAt l r i a ∧ EndAt l r j a
  turns : ∀ ⦃i j k a⦄, loose A H i → loose A H j → loose A H k → G.Adj i j → G.Adj j k →
    EndAt l r i a → EndAt l r j a → EndAt l r k a → i = k

theorem Chain.read (s : Chain G A H l r) (ok : Reads H l r p)
    (hi : loose A H i) : reading l r p i ≠ 0 := by
  obtain ⟨k,m,v⟩ := s.label i hi
  exact fun h => nonzero ok m ((v.value p).trans h)

def equalEdges (G : SimpleGraph V) (A H : V → Prop) (d : V → Ink) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ loose A H i ∧ loose A H j ∧ d i = d j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def shared (l r : V → U) (i j : V) := if EndAt l r j (l i) then l i else r i

theorem Chain.incident (s : Chain G A H l r)
    (hi : loose A H i) (hj : loose A H j) (e : G.Adj i j) :
    EndAt l r i (shared l r i j) ∧ EndAt l r j (shared l r i j) := by
  obtain ⟨a,⟨u,v⟩,_⟩ := s.meets hi hj e
  unfold shared
  split
  · exact ⟨.inl rfl,‹_›⟩
  rename_i off
  exact ⟨.inr rfl,by rw [u.resolve_left (fun h => off (h.symm ▸ v))]; exact v⟩

theorem Chain.thin (s : Chain G A H l r) (hi : loose A H i) :
    ∃ t : Finset V, t.card ≤ 2 ∧ ∀ j, loose A H j → G.Adj i j → j ∈ t := by
  classical
  have pick (a : U) : ∃ k, ∀ j, loose A H j → G.Adj i j → shared l r i j = a → j = k := by
    by_cases h : ∃ j, loose A H j ∧ G.Adj i j ∧ shared l r i j = a
    · obtain ⟨k,u,e,rfl⟩ := h
      refine ⟨k,fun j v f eq => ?_⟩
      obtain ⟨b,c⟩ := s.incident hi u e
      exact s.turns v hi u f.symm e (eq ▸ (s.incident hi v f).2) b c
    exact ⟨i,fun j v e u => (h ⟨j,v,e,u⟩).elim⟩
  choose v hv using pick
  refine ⟨{v (l i),v (r i)},Finset.card_le_two,?_⟩
  intro j u e
  rw [Finset.mem_insert,Finset.mem_singleton]
  exact (s.incident hi u e).1.imp (fun h => hv _ _ u e h.symm) (fun h => hv _ _ u e h.symm)

theorem ends (u : EndAt l r i a) (v : EndAt l r i b) (ne : a ≠ b) (p : U → Ink) :
    p a + p b = reading l r p i := by
  unfold reading
  rcases u with h|h <;> rcases v with f|f
  · exact (ne (h.symm.trans f)).elim
  · rw [h,f]
  · rw [h,f,add_comm]
  exact (ne (h.symm.trans f)).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
