import MettapediaFourColor.LocalPortInsertion

/-!
# Transporting a separating cut through a longer boundary

Keep the entire old exterior. Add one fresh vertex for each new
position and trace the new perimeter. The old perimeter edges remain
in place. Thus inserting one position across an edge of the exterior
adds a triangular ear. After an exchange a new vertex can be forgotten,
but all old vertices and their shared colours must be retained.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k l : ℕ} [NeZero k] [NeZero l] {W : Type} {H : SimpleGraph W} {z : Fin k → W}
namespace Insertion
variable (I : Insertion k l)

def trace (z : Fin k → W) (j : Fin l) : W ⊕ Fin l :=
  if I.pos (I.block j) = j then .inl (z (I.block j)) else .inr j

omit [NeZero k] [NeZero l] in
theorem old (z : Fin k → W) (i : Fin k) : I.trace z (I.pos i) = .inl (z i) := by
  simp [trace,I.left]

def base (H : SimpleGraph W) (l : ℕ) : SimpleGraph (W ⊕ Fin l) where
  Adj u v := ∃ x y, H.Adj x y ∧ u = .inl x ∧ v = .inl y
  symm := by
    constructor
    rintro u v ⟨x,y,h,rfl,rfl⟩
    exact ⟨y,x,h.symm,rfl,rfl⟩
  loopless := by
    constructor
    rintro u ⟨x,y,h,rfl,e⟩
    exact h.ne (Sum.inl.inj e)

omit [NeZero k] [NeZero l] in
theorem separate (p : W ⊕ Fin l → Ink) (a : Ink) (i j : Fin l)
    (b : W → F2)
    (flat : ∀ ⦃x y⦄, H.Adj x y → bit a (p (.inl x)) = bit a (p (.inl y)) → b x = b y)
    (read : ∀ r, b (z r) ≠ 0 ↔ between (I.block i) (I.block j) r) :
    Separates (base H l) p a (I.trace z) i j := by
  refine ⟨Sum.elim b (fun t => if between i j t then 1 else 0),?_,?_⟩
  · rintro _ _ ⟨x,y,e,rfl,rfl⟩ h
    exact flat e h
  intro t
  unfold trace
  split
  next eq => exact (read _).trans ((I.inside i j _).symm.trans (by rw [eq]))
  next =>
    change (if between i j t then (1 : F2) else 0) ≠ 0 ↔ between i j t
    by_cases h : between i j t <;> simp [h]

theorem divides (ring : Divides H z) : Divides (base H l) (I.trace z) := by
  intro p a i turn
  let v (j) := bit a (p (I.trace z j))
  by_cases two : ∃ j, I.block j = I.block i ∧ v j ≠ v (j+1) ∧ j ≠ i
  · obtain ⟨j,h,t,ne⟩ := two
    refine ⟨j,ne,t,I.separate p a i j (fun _ => 0) (fun _ _ _ _ => rfl) ?_⟩
    intro r
    rw [h]
    simp [between]
  have jump := I.only_jump v i turn (fun j e t => by_contra fun ne => two ⟨j,e,t,ne⟩)
  have oldbit (r) : v (I.pos r) = bit a (p (.inl (z r))) := by simp [v,I.old]
  rw [oldbit,oldbit] at jump
  obtain ⟨y,ne,t,b,f,read⟩ := ring (p ∘ Sum.inl) a (I.block i) jump
  obtain ⟨j,eq,out⟩ := I.find_jump v y (by rw [oldbit,oldbit]; exact t)
  refine ⟨j,fun same => ne (eq.symm.trans (congrArg I.block same)),out,
    I.separate p a i j b f ?_⟩
  rw [eq]
  exact read


end Insertion

/-- Add all cyclic edges while retaining every edge of the exterior. -/
def traced (H : SimpleGraph W) (z : Fin k → W) : SimpleGraph W where
  Adj u v := H.Adj u v ∨ (u ≠ v ∧ ∃ i,
    (u = z i ∧ v = z (i+1)) ∨ (v = z i ∧ u = z (i+1)))
  symm := by
    constructor
    rintro u v (e|⟨ne,i,t⟩)
    · exact .inl e.symm
    exact .inr ⟨ne.symm,i,t.symm⟩
  loopless := by
    constructor
    rintro u (e|⟨ne,_⟩)
    · exact e.ne rfl
    exact ne rfl

theorem trace_proper {p : W → Ink} (ok : Vertex.Proper H p) (e : Proper (p ∘ z)) :
    Vertex.Proper (traced H z) p := by
  rintro x y (edge|⟨_,i,h⟩)
  · exact ok edge
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e i
  exact (e i).symm

theorem Divides.traced (b : Divides H z) : Divides (traced H z) z := by
  intro p a i t
  obtain ⟨j,ne,u,f,ok,read⟩ := b p a i t
  refine ⟨j,ne,u,f,?_,read⟩
  have side (x : Fin k) (s : bit a (p (z x)) = bit a (p (z (x+1)))) :
      f (z x) = f (z (x+1)) := by
    have xi : x ≠ i := by rintro rfl; exact t s
    have xj : x ≠ j := by rintro rfl; exact u s
    apply (show ∀ x y : F2, (x ≠ 0 ↔ y ≠ 0) → x = y by decide +kernel)
    rw [read,read]
    unfold between
    have e : (x+1).val = (x.val + 1) % k := by
      rw [Fin.val_add, Fin.val_one',Nat.add_mod_mod]
    by_cases h : x.val + 1 < k
    · rw [Nat.mod_eq_of_lt h] at e
      omega
    rw [show x.val + 1 = k by omega,Nat.mod_self] at e
    omega
  rintro x y (edge|⟨_,r,h⟩) eq
  · exact ok edge eq
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact side r eq
  exact (side r eq.symm).symm

end
end FourColor.Augment.Local.Port.Dual
