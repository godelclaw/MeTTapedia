import MettapediaFourColor.LocalPortExact

/-!
# Joining exchanges through one boundary mask

Two graphs on the same vertex set may share edges as well as vertices.
Assume every vertex incident on both sides is on the listed interface.
Movements at a fixed difference on the union agree exactly with the
intersection of the two mask relations. The witness is a sequence
on the union, even if a component passes through the interface many
times.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts
variable {K : SimpleGraph W} {m n : Fin k → Fin k} {t : Fin k → F2}

def Joined (H K : SimpleGraph W) (z : Fin k → W) :=
  ∀ ⦃x y v⦄, H.Adj x y → K.Adj x v → ∃ i, z i = x

def Admits (H : SimpleGraph W) (p : W → Ink) (a : Ink) (z : Fin k → W) (t : Fin k → F2) :=
  ∃ b, Flat H p a b ∧ b ∘ z = t

omit [NeZero k] in
theorem Admits.join (e : Joined H K z) :
    Admits (H ⊔ K) p a z t ↔ Admits H p a z t ∧ Admits K p a z t := by
  constructor
  · rintro ⟨b,h,r⟩
    exact ⟨⟨b,fun _ _ d => h (.inl d),r⟩,⟨b,fun _ _ d => h (.inr d),r⟩⟩
  rintro ⟨⟨b,f,r⟩,⟨c,g,s⟩⟩
  let u (x) := if ∃ y, H.Adj x y then b x else c x
  have useH {x y} (e : H.Adj x y) : u x = b x := ite_eq_left ⟨y,e⟩
  have useK {x y} (d : K.Adj x y) : u x = c x := by
    unfold u
    split
    next t =>
      obtain ⟨v,h⟩ := t
      obtain ⟨i,rfl⟩ := e h d
      exact congrFun (r.trans s.symm) i
    rfl
  refine ⟨u,?_,?_⟩
  · rintro x y (adj|adj) same
    · exact (useH adj).trans ((f adj same).trans (useH adj.symm).symm)
    exact (useK adj).trans ((g adj same).trans (useK adj.symm).symm)
  funext i
  simp only [Function.comp_apply,u]
  split
  · exact congrFun r i
  exact congrFun s i

variable [Finite W]

omit [NeZero k] in
theorem Admits.iff_sweep (ok : Vertex.Proper H p) (nz : a ≠ 0) :
    Admits H p a z t ↔ ∃ q, sweep H a p q ∧ q ∘ z = paint (p ∘ z) a t := by
  constructor
  · rintro ⟨b,h,rfl⟩
    exact ⟨_,h.run ok nz,rfl⟩
  rintro ⟨q,h,e⟩
  obtain ⟨b,f,rfl⟩ := h.read ok nz
  exact ⟨b,f,paint_inj (p := p ∘ z) nz e⟩

theorem join (ok : Vertex.Proper (H ⊔ K) p) (nz : a ≠ 0) (e : Joined H K z)
    (left : PlanarCuts H z) (right : PlanarCuts K z)
    (f : Reads H p a z m) (g : Reads K p a z n) :
    (∃ q, sweep (H ⊔ K) a p q ∧ q ∘ z = paint (p ∘ z) a t) ↔
      Selects m t ∧ Selects n t := by
  rw [← Admits.iff_sweep ok nz,Admits.join e,f.selects,g.selects,
    left.allows_iff,right.allows_iff]
  rfl

omit [Finite W] in
theorem keep (ok : Vertex.Proper H p) (nz : a ≠ 0) (path : sweep H a p q)
    (r : Reads H p a z m) : Reads H q a z m := by
  obtain ⟨b,_,rfl⟩ := path.read ok nz
  obtain ⟨⟨inv,moved,rev,non⟩,read⟩ := r
  refine ⟨⟨inv,?_,?_,non⟩,?_⟩
  · simpa only [Turn,Function.comp_apply,paint_bit] using moved
  · simpa only [Function.comp_apply,paint_bit] using rev
  simpa only [Pair,Separates,paint_bit] using read

end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
