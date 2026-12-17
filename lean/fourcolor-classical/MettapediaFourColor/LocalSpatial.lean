import MettapediaFourColor.LocalWindow

/-! # Strict paths with simultaneous edit and distance bounds -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M N : SimpleGraph V} {p q : V → F2}
  {S T : Finset V} {w k R : ℕ} {c : V}

def Both (G : SimpleGraph V) (w r : ℕ) : Region V := fun E => Width w E ∧ Radius G r E

omit [Fintype V] in
theorem both (e : Edits w M N) (d : ∀ i j, Change M N i j → G.dist c i ≤ R) :
    Fits (Both G w R) (Change M N) := by
  obtain ⟨E,k,h⟩ := e
  let P := fun t : Sym2 V => ∃ i j, Change M N i j ∧ s(i,j) = t
  refine ⟨E.filter P,⟨(Finset.card_filter_le _ _).trans k,c,?_⟩,
    fun i j a => Finset.mem_filter.mpr ⟨h i j a,i,j,a,rfl⟩⟩
  intro i j m
  obtain ⟨u,v,b,t⟩ := (Finset.mem_filter.mp m).2
  have rev : Change M N v u :=
    b.imp (fun a => ⟨a.1.symm,fun y => a.2 y.symm⟩) (fun a => ⟨a.1.symm,fun y => a.2 y.symm⟩)
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨d _ _ b,d _ _ rev⟩
  exact ⟨d _ _ rev,d _ _ b⟩

omit [Fintype V] in
theorem Change.via {i j : V} (h : Change M N i j) (P : SimpleGraph V) :
    Change M P i j ∨ Change P N i j := by
  by_cases e : P.Adj i j
  · exact h.elim (fun d => .inr (.inl ⟨e,d.2⟩)) (fun d => .inl (.inr ⟨e,d.2⟩))
  exact h.elim (fun d => .inl (.inl ⟨d.1,e⟩)) (fun d => .inr (.inr ⟨d.1,e⟩))

structure SpatialSweep (G N : SimpleGraph V) (w k R : ℕ) where
  valid : Finset V → Prop
  start : valid ∅
  finish : valid Finset.univ
  closed : ∀ S, valid S → Sealed G N S
  space : ∀ S T, valid S → valid T → S ⊆ T → (T \ S).card ≤ 36*w + 4*k →
    ∃ c, NearSection G S c R ∧ NearSection G T c R ∧ ∀ x ∈ T \ S, G.dist c x ≤ R
  order : Relation.ReflTransGen (fun S T : Finset V =>
    S ⊆ T ∧ (T \ S).card ≤ k ∧ Seam G w T ∧ valid T) ∅ Finset.univ

theorem spatial_strict [DecidableRel G.Adj] (g : Geometry G) (h : Peak G p)
    (t : State G N q) (f : ∀ i, ¬ Free N i) (o : SpatialSweep G N w k R) :
    StrictPath (Both G (78*w + 8*k) (R + 2*w + 2)) (now (base (h.stable g))) (now t) := by
  have m := h.stable g
  have n : PairingChange G N := ⟨t.sub,t.unique⟩
  refine sample g h t f o.valid (Window G (req G p) N w) _ o.start o.finish
    (window_same ?_) (window_same ?_) ?_ ?_ o.order
  · change join (req G p) N ∅ = req G p
    ext; simp [join]
  · change join (req G p) N Finset.univ = N
    ext; simp [join]
  · exact fun T e v => (o.closed T v).stage g t f h e
  intro S T s e sub vs vt cost a b l r x y
  have block := h.block g s e sub
  obtain ⟨c,u,v,d⟩ := o.space S T vs vt sub (by omega)
  apply both (c := c) (h.short_jump g n s e sub cost l r)
  intro i j change
  rcases Change.via change (join (req G p) N S) with l'|r'
  · exact x c R u i j (Or.symm l')
  rcases Change.via r' (join (req G p) N T) with l'|r'
  · have := joined_radius g m n sub d i j l'
    omega
  exact y c R v i j r'

end
end FourColor.Augment.Local
