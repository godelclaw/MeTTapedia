import MettapediaFourColor.LocalPortDuplexGap

/-!
# Equality of one bit throughout the exterior
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}
  {C : Set W}

/-- The two fields agree after forgetting the direction e. -/
def Line (p q : W → Ink) (e : Ink) := ∀ i, p i = q i ∨ p i + e = q i

theorem Line.refl (p : W → Ink) (e : Ink) : Line p p e := fun _ => .inl rfl

theorem Line.symm (h : Line p q e) : Line q p e := fun i =>
  (show ∀ u v e : Ink, u = v ∨ u + e = v → v = u ∨ v + e = u by decide +kernel)
    _ _ _ (h i)

theorem Line.trans (h : Line p q e) (j : Line q r e) : Line p r e := fun i =>
  (show ∀ u v w e : Ink, (u = v ∨ u + e = v) → (v = w ∨ v + e = w) →
    u = w ∨ u + e = w by decide +kernel) _ _ _ _ (h i) (j i)

theorem Line.only (h : Line p q e) (k : Line p q f) (ne : e ≠ f) : p = q := by
  funext i
  rcases h i with u|u
  · exact u
  rcases k i with v|v
  · exact v
  exact (ne (add_left_cancel (u.trans v.symm))).elim

theorem switched (p : W → Ink) (a b : Ink) (C : Set W) :
    Line p (trade p a b C) (a + b) := by
  intro i
  rw [trade]
  split
  · exact (show ∀ u a b : Ink, u = Equiv.swap a b u ∨ u+(a + b) = Equiv.swap a b u by
      decide +kernel) _ _ _
  exact .inl rfl

theorem twin (m : Names a b c d) : a+b = c+d :=
  (show ∀ u v r s : Ink, u ≠ v → u ≠ r → u ≠ s → v ≠ r → v ≠ s → r ≠ s →
    u+v = r+s by decide +kernel) _ _ _ _ m.ab m.ac m.ad m.bc m.bd m.cd

theorem Line.steady (h : Line p q (a + b))
    (ok : Vertex.Proper (Binary.Restore.holeAt G x) p)
    (oq : Vertex.Proper (Binary.Restore.holeAt G x) q) :
    Steady G (sites x p a b) (fun i => if p i = q i then 0 else 1) := by
  intro i j ij hi hj
  have v : (Binary.Restore.holeAt G x).Adj i j := ⟨hi.1,hj.1,ij⟩
  have r : p i + p j = a+b := by
    have e := ok v
    rcases hi.2 with u|u <;> rcases hj.2 with w|w <;> rw [u,w] <;> grind [add_comm]
  exact (show ∀ a b c d : Ink, c ≠ d → (a = c ∨ a+(a + b) = c) →
      (b = d ∨ b+(a + b) = d) →
      (if a = c then (0 : F2) else 1) = if b = d then 0 else 1 by decide +kernel)
    _ _ _ _ (oq v) (r.symm ▸ h i) (r.symm ▸ h j)

variable [Fintype W]

theorem Line.front (h : Line p q (a + b))
    (ok : Vertex.Proper (Binary.Restore.holeAt G x) p)
    (oq : Vertex.Proper (Binary.Restore.holeAt G x) q)
    (fg : ∀ i, G.Adj x i → p i = q i)
    (n : hidden G x p a b = 0) (hi : sites x p a b i) : p i = q i := by
  have r : near G x (piece G (sites x p a b) i) := by
    by_contra v
    exact (Nat.ne_of_gt (Finset.card_pos.mpr
      ⟨_,Finset.mem_filter.mpr ⟨present G hi,v⟩⟩)) n
  obtain ⟨j,u,e⟩ := r
  have s := u.2 _ (h.steady ok oq)
  simpa [fg j e] using s

theorem Line.fixed (h : Line p q (a + b)) (m : Names a b c d)
    (ok : Vertex.Proper (Binary.Restore.holeAt G x) p)
    (oq : Vertex.Proper (Binary.Restore.holeAt G x) q)
    (fg : ∀ i, G.Adj x i → p i = q i) (eq : p x = q x)
    (n : hidden G x p a b = 0) (k : hidden G x p c d = 0) : p = q := by
  funext i
  by_cases u : i = x
  · exact u.symm ▸ eq
  by_cases v : p i = a ∨ p i = b
  · exact h.front ok oq fg n ⟨u,v⟩
  rw [twin m] at h
  exact h.front ok oq fg k ⟨u,(m.cover (p i)).resolve_left (fun e => v (.inl e))
    |>.resolve_left (fun e => v (.inr e))⟩

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
