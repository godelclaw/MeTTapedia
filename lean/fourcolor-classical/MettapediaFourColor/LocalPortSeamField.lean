import MettapediaFourColor.LocalPortSeamDrop

/-!
# Independent control of the hats at turns

Minimize the number of turns within one reachable class. A switch
at a turn leaves all seams and all other turn hats fixed. It may
still change a hat over two equal seams. Each such interaction also
permits moving the turn onto that position.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink}
  {n : ℕ} [NeZero n] {z : Fin (2 * n) → W} {i j : Fin n}

structure Tight (H : SimpleGraph W) (z : Fin (2 * n) → W) (p : W → Ink) : Prop where
  disk : Divides H z
  rim : ∀ t, H.Adj (z t) (z (t + 1))
  ok : Vertex.Proper H p
  least : ∀ q, Vertex.Route H p q → (turns (p ∘ z)).card ≤ (turns (q ∘ z)).card

theorem Tight.proper (b : Tight H z p) : Proper (p ∘ z) := fun _ => b.ok (b.rim _)

theorem Tight.later (b : Tight H z p) (e : Vertex.Route H p q)
    (same : ∀ k, q (z (seam k)) = p (z (seam k))) : Tight H z q where
  disk := b.disk
  rim := b.rim
  ok := Vertex.route_proper b.ok e
  least r w := by
    have eq : turns (q ∘ z) = turns (p ∘ z) := by
      ext k
      simp only [mem_turns,Function.comp_apply,same]
    rw [eq]
    exact b.least _ (e.trans w)

variable [Finite W]

omit [Finite W] in
theorem tight_start (disk : Divides H z) (rim : ∀ t, H.Adj (z t) (z (t + 1)))
    (ok : Vertex.Proper H p) : ∃ q, Vertex.Route H p q ∧ Tight H z q := by
  classical
  have ex : ∃ k, ∃ q, Vertex.Route H p q ∧ (turns (q ∘ z)).card = k :=
    ⟨_,p,.refl,rfl⟩
  obtain ⟨q,e,c⟩ := Nat.find_spec ex
  refine ⟨q,e,disk,rim,Vertex.route_proper ok e,?_⟩
  intro r f
  rw [c]
  exact Nat.find_min' ex ⟨r,e.trans f,rfl⟩

abbrev thread (H : SimpleGraph W) (p : W → Ink) (z : Fin (2 * n) → W) (i : Fin n) :=
  Vertex.chains H p (jump (p ∘ z) i)

abbrev swivel (H : SimpleGraph W) (p : W → Ink) (z : Fin (2 * n) → W) (i : Fin n) :=
  Vertex.flip H p (jump (p ∘ z) i) (z (hat i))

theorem Tight.hit (b : Tight H z p) (c : i ∈ turns (p ∘ z)) {h : Fin (2 * n)}
    (along : h = hat j ∨ h = seam j) (ne : i ≠ j)
    (w : (thread H p z i).Reachable (z (hat i)) (z h)) :
    h = hat j ∧ j ∉ turns (p ∘ z) ∧
      bit (jump (p ∘ z) i) (p (z (seam j))) ≠ bit (jump (p ∘ z) i) (p (z (hat i))) := by
  obtain ⟨r,e,t⟩ := b.disk.trade b.ok (active c) w
  exact replace b.proper c along ne (linked_bit (p := p) w) (t ▸ b.least _ e)

theorem Tight.keeps (b : Tight H z p) (c : i ∈ turns (p ∘ z)) (j : Fin n) :
    swivel H p z i (z (seam j)) = p (z (seam j)) := by
  refine ite_eq_right (fun w => ?_)
  by_cases e : i = j
  · subst j
    exact (split b.proper c).1 (linked_bit (p := p) w)
  have := (b.hit c (Or.inr rfl) e w).1
  simp only [seam,hat,Fin.ext_iff] at this
  omega

theorem Tight.other (b : Tight H z p) (c : i ∈ turns (p ∘ z))
    (d : j ∈ turns (p ∘ z)) (ne : i ≠ j) :
    swivel H p z i (z (hat j)) = p (z (hat j)) :=
  ite_eq_right fun w => (b.hit c (Or.inl rfl) ne w).2.1 d

omit [Finite W] in
theorem swivel_path (c : i ∈ turns (p ∘ z)) :
    Vertex.Route H p (swivel H p z i) :=
  Relation.ReflTransGen.single ⟨_,active c,_,rfl⟩

omit [Finite W] in
theorem swivel_here (c : i ∈ turns (p ∘ z)) :
    swivel H p z i (z (hat i)) ≠ p (z (hat i)) := by
  unfold swivel Vertex.flip
  rw [ite_eq_left (show (thread H p z i).Reachable (z (hat i)) (z (hat i)) from .rfl)]
  exact (show ∀ x a : Ink, a ≠ 0 → x + a ≠ x by decide +kernel) _ _ (active c)

end
end FourColor.Augment.Local.Port.Dual.RingWalk
