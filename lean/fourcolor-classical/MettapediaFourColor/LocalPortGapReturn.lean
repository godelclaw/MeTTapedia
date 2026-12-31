import MettapediaFourColor.LocalPortStretch
import MettapediaFourColor.LocalPortTrade
import MettapediaFourColor.LocalPortShores

/-!
# The next visit of an actual component supplies a return

Mark just the component before a turn. Apply separation to this
marking. The far end has to come back to the marked component,
and every other visit to it is on the outside of the same gap.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p : W → Ink}
  {n : ℕ} [NeZero n] {z : Fin n → W} {i j : Fin n} {a : Ink}

structure Return (H : SimpleGraph W) (p : W → Ink) (a : Ink)
    (z : Fin n → W) (i j : Fin n) : Prop where
  other : j ≠ i
  turn : Turn (p ∘ z) a j
  joins : (Vertex.chains (Dual.traced H z) p a).Reachable (z i) (z (j+1))
  gap : Separates (Dual.traced H z) p a z i j

theorem pair_edge {x y : W} (nz : a ≠ 0) (hp : Vertex.Proper H p)
    (adj : H.Adj x y) (same : bit a (p x) = bit a (p y)) :
    (Vertex.chains H p a).Adj x y :=
  ⟨adj,(show ∀ x y a : Ink, a ≠ 0 → x ≠ y → bit a x = bit a y → x+y = a
    by decide +kernel) _ _ _ nz (hp adj) same⟩

theorem Divides.next_visit (disk : Divides H z) (hp : Vertex.Proper H p)
    (nz : a ≠ 0) (ok : Proper (p ∘ z)) (turn : Turn (p ∘ z) a i) :
    ∃ j, Return H p a z i j := by
  let J := Vertex.chains (Dual.traced H z) p a
  let C := J.Reachable (z i)
  have old := trace_proper hp ok
  have inside : C (z i) := .rfl
  have outside : ¬ C (z (i+1)) := fun e => turn (linked_bit e).symm
  let tag (u : W) := if C u then p (z i) else p (z (i+1))
  have side {x y : W} (e : J.Adj x y) : tag x = tag y := by
    have same : C x ↔ C y :=
      ⟨fun g => g.trans e.reachable,fun g => g.trans e.symm.reachable⟩
    simp only [tag,same]
  have jump : Turn (tag ∘ z) a i := by
    simp only [Turn,Function.comp_apply,tag,inside,outside,↓reduceIte]
    exact turn
  obtain ⟨j,ne,hit,b,stay,label⟩ := disk.traced tag a i jump
  have flat {x y : W} (e : J.Adj x y) : b x = b y :=
    stay e.1 (congrArg (bit a) (side e))
  have boundary := shore_jumps (t := b ∘ z) ne.symm label
  have sides := shore_sides (t := b ∘ z) ne.symm label
  have gone : ¬ C (z j) := by
    intro reach
    have same : b (z i) = b (z j) := by
      change J.Reachable _ _ at reach
      rw [reachable_iff_reflTransGen] at reach
      generalize z j = v at reach ⊢
      induction reach with
      | refl => rfl
      | tail _ adj ih => exact ih.trans (flat adj)
    exact (boundary i).mpr (.inl rfl) (same.trans sides.2.symm)
  have back : C (z (j+1)) := by
    by_contra no
    apply hit
    simp only [Function.comp_apply,tag,gone,no,↓reduceIte]
  refine ⟨j,ne,?_,back,b,fun _ _ e eq => flat (pair_edge nz old e eq),label⟩
  intro eq
  have adj : (Dual.traced H z).Adj (z j) (z (j+1)) :=
    .inr ⟨fun e => ok j (congrArg p e),j,.inl ⟨rfl,rfl⟩⟩
  exact gone (back.trans (pair_edge nz old adj eq).symm.reachable)

theorem Return.separates (r : Return H p a z i j) : Separates H p a z i j := by
  obtain ⟨b,h,e⟩ := r.gap
  exact ⟨b,fun _ _ xy => h (.inl xy),e⟩

theorem Return.opposite (r : Return H p a z i j) :
    bit a (p (z i)) ≠ bit a (p (z j)) :=
  fun eq => r.turn (eq.symm.trans (linked_bit r.joins).symm)

theorem Return.first (r : Return H p a z i j) {s : Fin n}
    (c : (Vertex.chains (Dual.traced H z) p a).Reachable (z i) (z s)) :
    between i j i ↔ between i j s := r.gap.fixed c

end
end FourColor.Augment.Local.Port.Dual
