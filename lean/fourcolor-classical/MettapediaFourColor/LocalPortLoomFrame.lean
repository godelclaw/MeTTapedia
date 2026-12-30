import MettapediaFourColor.LocalPortLoomBand

/-!
# Stretching several strips with common poles
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V I : Type}

structure Frame (V I : Type) where
  core : Edges V
  rail : I → Rail V

def edgeSet (E : Edges V) (L : I → Edges V) (u v : V) :=
  (u,v) ∈ E ∨ ∃ i, (u,v) ∈ L i

def graph (E : Edges V) (L : I → Edges V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (edgeSet E L u v ∨ edgeSet E L v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem sat_iff {p : V → Ink} {E : Edges V} {L : I → Edges V} :
    (Sat E p ∧ ∀ i, Sat (L i) p) ↔ ∀ u v, edgeSet E L u v → p u ≠ p v := by
  constructor
  · rintro ⟨e, l⟩ u v (a | ⟨i,a⟩)
    · exact e _ a
    · exact l i _ a
  · intro h
    exact ⟨fun ⟨u,v⟩ a => h u v (.inl a),
      fun i ⟨u,v⟩ a => h u v (.inr ⟨i,a⟩)⟩

theorem proper {p : V → Ink} {E : Edges V} {L : I → Edges V}
    (h : Sat E p ∧ ∀ i, Sat (L i) p) : Vertex.Proper (graph E L) p := by
  rintro i j ⟨_, e|e⟩
  · exact sat_iff.mp h i j e
  · exact (sat_iff.mp h j i e).symm

theorem constraints {p q : V → Ink} {E : Edges V} {L : I → Edges V}
    (h : Sat E p ∧ ∀ i, Sat (L i) p) (e : Vertex.Proper (graph E L) q) :
    Sat E q ∧ ∀ i, Sat (L i) q :=
  sat_iff.mpr fun i j a => e (i := i) (j := j)
    ⟨fun eq => sat_iff.mp h i j a (congrArg p eq), .inl a⟩

abbrev Site (V : Type) {I : Type} (n : I → ℕ) :=
  V ⊕ (Σ i, Fin (n i) × Fin 6)

variable (F : Frame V I) (n : I → ℕ)

def cell (i : I) (j : Fin (n i)) : Cell (Site V n) :=
  let v : Fin 6 → Site V n := fun k => .inr ⟨i,j,k⟩
  ((v 0,v 1),(v 2,v 3),(v 4,v 5))

def pitch (K : Rail V) : Fin 6 → V :=
  ![K.stop.1,K.start.1,K.start.2,K.stop.1,K.start.1,K.start.2]

def Frame.fold : Site V n → V
  | .inl v => v
  | .inr ⟨i,_,k⟩ => pitch (F.rail i) k

def Frame.shortEdges (i : I) : Edges V :=
  let K := F.rail i
  links K.poles K.start K.stop

def Frame.longEdges (i : I) : Edges (Site V n) :=
  let K := (F.rail i).map (Sum.inl : V → Site V n)
  band K.poles K.start K.stop (cell n i)

def Frame.short := graph F.core F.shortEdges

def Frame.long :=
  graph (F.core.map (Prod.map Sum.inl Sum.inl)) (F.longEdges n)

def Frame.Tight (p : V → Ink) :=
  Sat F.core p ∧ ∀ i, (F.rail i).cross p

def Frame.Wide (q : Site V n → Ink) :=
  Sat F.core (q ∘ Sum.inl) ∧ ∀ i,
    let K := F.rail i
    Thread (read (q ∘ Sum.inl) K.poles) (read (q ∘ Sum.inl) K.start)
      (read (q ∘ Sum.inl) K.stop) (six q ∘ cell n i)

variable {F n} {p : V → Ink} {q : Site V n → Ink}

theorem Frame.tight : F.Tight p ↔ Sat F.core p ∧ ∀ i, Sat (F.shortEdges i) p :=
  and_congr_right fun _ => forall_congr' fun _ => (links_iff _ _ _).symm

theorem Frame.wide : F.Wide n q ↔
    Sat (F.core.map (Prod.map Sum.inl Sum.inl)) q ∧ ∀ i, Sat (F.longEdges n i) q := by
  apply and_congr
  · constructor
    · rintro e x mem
      obtain ⟨y,h,rfl⟩ := List.mem_map.mp mem
      exact e y h
    · intro e y h
      exact e _ (List.mem_map.mpr ⟨y,h,rfl⟩)
  · exact forall_congr' fun i => (band_iff ((F.rail i).map Sum.inl).poles
      ((F.rail i).map Sum.inl).start ((F.rail i).map Sum.inl).stop (cell n i)).symm

theorem Frame.Tight.proper (e : F.Tight p) : Vertex.Proper F.short p :=
  Loom.proper (Frame.tight.mp e)

theorem Frame.Wide.proper (e : F.Wide n q) : Vertex.Proper (F.long n) q :=
  Loom.proper (Frame.wide.mp e)

theorem Frame.Wide.readback {u : Site V n → Ink} (e : F.Wide n q)
    (ok : Vertex.Proper (F.long n) u) : F.Wide n u :=
  Frame.wide.mpr (constraints (Frame.wide.mp e) ok)

theorem Frame.stripe (i : I) (j : Fin (n i)) :
    six (p ∘ F.fold n) (cell n i j) = (F.rail i).stripe p := rfl

theorem Frame.factor (f : ∀ i j, six q (cell n i j) = (F.rail i).stripe p)
    (h : q ∘ Sum.inl = p) : q = p ∘ F.fold n := by
  funext v
  rcases v with v | ⟨i,j,k⟩
  · exact congrFun h v
  · have e := (f i j).trans (Frame.stripe (F := F) (n := n) i j).symm
    rw [six, six, Prod.mk.injEq, Prod.mk.injEq] at e
    simp only [read, Prod.mk.injEq] at e
    fin_cases k
    · exact e.1.1
    · exact e.1.2
    · exact e.2.1.1
    · exact e.2.1.2
    · exact e.2.2.1
    · exact e.2.2.2

end
end FourColor.Augment.Local.Port.Vertex.Loom
