import Mettapedia.Combinatorics.WitnessRigidity.PriorityMixed

/-!
# Composing chains on prescribed sets of witnesses

Intermediate domains specify which assignments remain available
for the next block. They may be smaller than the actual solution
sets. Signed substitutions can transport a whole chain at once.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {ι J H : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H] {P : Finset ι → Prop}
  {D E G : Set (Finset J)} {D' E' : Set (Finset H)} {m n k : ℕ}

open Corner

def Steps (P : Finset ι → Prop) (D E : Set (Finset J)) (n : ℕ) :=
  E ⊆ D ∧ ∃ (I : Type) (ord : LinearOrder I) (fin : Fintype I),
    letI := ord
    letI := fin
    Fintype.card I = n ∧ ∃ Q : I → Finset J → Prop,
      (∀ i, Minor P (Q i)) ∧ (∀ i, ∀ x ∈ E, Q i x) ∧
      ∀ i, ∃ x ∈ D, ¬ Q i x ∧ ∀ j, j < i → Q j x

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem Steps.empty (sub : E ⊆ D) : Steps P D E 0 :=
  ⟨sub,Fin 0,inferInstance,inferInstance,Fintype.card_fin _,fun _ _ => True,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem Steps.single (sub : E ⊆ D) {R : Finset J → Prop}
    (h : Minor P R) (z : ∀ x ∈ E, R x) (w : ∃ x ∈ D, ¬ R x) : Steps P D E 1 := by
  obtain ⟨x,hx,b⟩ := w
  exact ⟨sub,Fin 1,inferInstance,inferInstance,Fintype.card_fin _,fun _ => R,
    fun _ => h,fun _ => z,fun i => ⟨x,hx,b,fun j l => (by omega : False).elim⟩⟩

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem Steps.append (h : Steps P D E m) (g : Steps P E G n) :
    Steps P D G (m+n) := by
  obtain ⟨sub,I,_,_,rfl,u,hu,zu,wu⟩ := h
  obtain ⟨sub',L,_,_,rfl,v,hv,zv,wv⟩ := g
  let Q (i : I ⊕ₗ L) := Sum.elim u v (ofLex i)
  refine ⟨sub'.trans sub,I ⊕ₗ L,inferInstance,inferInstance,by simp,Q,?_,?_,?_⟩
  · intro i
    rcases i with i|i
    · exact hu i
    · exact hv i
  · intro i x hx
    rcases i with i|i
    · exact zu i _ (sub' hx)
    · exact zv i _ hx
  intro i
  rcases i with i|i
  ·
    obtain ⟨x,hx,b,e⟩ := wu i
    refine ⟨x,hx,b,fun j l => ?_⟩
    rcases j with j|j
    · exact e j (Sum.Lex.inl_lt_inl_iff.mp l)
    · exact (Sum.Lex.not_inr_lt_inl l).elim
  ·
    obtain ⟨x,hx,b,e⟩ := wv i
    refine ⟨x,sub hx,b,fun j l => ?_⟩
    rcases j with j|j
    · exact zu j _ hx
    · exact e j (Sum.Lex.inr_lt_inr_iff.mp l)

omit [Fintype ι] [Fintype H] [DecidableEq H] in
theorem Steps.pull (h : Steps P D E n) {p : Finset H → Finset J} (hp : AffineBits F p)
    (sub : E' ⊆ D') (onto : ∀ x ∈ D, ∃ y ∈ D', p y = x) (ok : ∀ y ∈ E', p y ∈ E) :
    Steps P D' E' n := by
  obtain ⟨_,I,o,f,len,Q,u,z,w⟩ := h
  refine ⟨sub,I,o,f,len,fun i y => Q i (p y),?_,fun i y hy => z i _ (ok y hy),?_⟩
  · intro i
    obtain ⟨v,hv,e⟩ := u i
    exact ⟨fun y => v (p y),fun j => (hv j).comp hp,fun y => e (p y)⟩
  intro i
  obtain ⟨x,hx,b,g⟩ := w i
  obtain ⟨y,hy,rfl⟩ := onto x hx
  exact ⟨y,hy,b,g⟩

omit [Fintype ι] [Fintype H] in
theorem Steps.relabel (h : Steps P Set.univ ({∅} : Set (Finset J)) n) (e : J ≃ H) :
    Steps P Set.univ ({∅} : Set (Finset H)) n := by
  apply h.pull (p := fun s => s.map e.symm.toEmbedding) _ (Set.subset_univ _)
  · intro x _
    exact ⟨x.map e.toEmbedding,Set.mem_univ _,by ext; simp⟩
  · intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    simp
  intro i
  have eq (s : Finset H) : bit F i (s.map e.symm.toEmbedding) = bit F (e i) s := by
    simp [bit]
  simp_rw [eq]
  exact LinearForm.bit _ _

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem Steps.realize (h : Steps P Set.univ E n) (sat : Bool) (p : sat = true → E.Nonempty)
    (k : ℕ) : k * n ∈ costs P J k sat := by
  obtain ⟨_,I,ord,fin,rfl,Q,u,z,w⟩ := h
  let B i x := ¬ Q i x
  have c : Chain B Set.univ univ := by
    intro i _
    obtain ⟨x,hx,b,g⟩ := w i
    exact ⟨x,hx,b,fun j _ l => not_not.mpr (g j l)⟩
  refine ⟨Copies (univ : Finset I) k,inferInstance,repeated B univ k,univ,?_,?_,?_⟩
  · intro i _
    simpa [repeated,B] using u (ofLex i).1
  · intro hs
    obtain ⟨x,hx⟩ := p hs
    exact ⟨x,Set.mem_univ _,fun _ _ => not_not.mpr (z _ x hx)⟩
  rw [c.replicate]
  simp [Copies,mul_comm]

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
