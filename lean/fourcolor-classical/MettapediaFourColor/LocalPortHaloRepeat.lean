import MettapediaFourColor.LocalPortHaloChain

/-!
# Every block repeats the same colouring

The pole values need only be read at the two ends. Across an
arbitrary number of intervening seams, the two readings being
compared are consecutive entries from the same original belt.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

open Place
variable {k : ℕ}

theorem repeat_colour {w : Site I → Ink} (move : ∀ i, s i ≠ i)
    (ok : Vertex.Proper (band s) w) (copy : ∀ b i, w (b, c i) = w (b, u (s i))) (k : ℕ) :
    Vertex.Proper (chain s k) (fun v => w (project v)) := by
  have b := belt ok move
  have one : ∀ {i j}, Span s k i j → w (project i) ≠ w (project j) := by
    intro i j e
    cases e with
    | localEdge _ t _ _ =>
      rw [at_point,at_point]
      exact ok (t.edge move)
    | link j i =>
      change w (false,c i) ≠ w (true,c i)
      rw [copy,copy]
      exact b.straight _
    | skew j i =>
      change w (false,c (s i)) ≠ w (true,c i)
      rw [copy,copy]
      exact b.slant _
  exact fun _ _ e => e.2.elim one (fun t => (one t).symm)

theorem chain_colour (n k : ℕ) :
    Islands.Sides.paintable (chain (FiniteAntiprism.cycle n) k) := by
  obtain ⟨p⟩ := FiniteAntiprism.all_four_colourable n
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Ink = 4)
  have ok : Vertex.Proper (FiniteAntiprism.graph n) (fun i => e.symm (p i)) :=
    fun _ _ a => e.symm.injective.ne (p.valid a)
  obtain ⟨w,h,_,_,copy⟩ := restore ok
  exact ⟨_,repeat_colour (FiniteAntiprism.no_fixed n) h copy k⟩

theorem sub_belt {w : Node k I → Ink} (ok : Vertex.Proper (chain s k) w)
    (move : ∀ i, s i ≠ i) (j : Fin (k + 1)) :
    Belt s (fun i => w (site j false (u i))) (fun i => w (site j true (u i))) :=
  ⟨fun i => ok (internal move j (.disk false (.uu i)) (by simp) (by simp)),
   fun i => ok (internal move j (.disk true (.uu i)) (by simp) (by simp)),
   fun i => ok (internal move j (.cross i) (by simp) (by simp)),
   fun i => ok (internal move j (.diag i) (by simp) (by simp))⟩

def cut (f : Node k I → ℕ) (j : Fin (k + 1)) (b : Bool) (a : Place I) :=
  if a = pole then 0 else f (site j b a)

def choice (s : Equiv.Perm I) (k : ℕ) (f : Node k I → ℕ) :=
  (∀ a, f a ≤ 1) ∧ ∀ ⦃a b⦄, (chain s k).Adj a b → f a + f b ≤ 1

theorem choice.read {f : Node k I → ℕ} (a : choice s k f) (move : ∀ i, s i ≠ i)
    (j : Fin (k + 1)) (b : Bool) : Picks s (cut f j b) := by
  intro i l e
  unfold cut
  split_ifs with x y z
  · decide
  · rw [zero_add]
    exact a.1 _
  · rw [add_zero]
    exact a.1 _
  exact a.2 (internal move j (.disk b e) x z)
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
