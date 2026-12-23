import MettapediaFourColor.LocalPortJoint

/-!
# Cancellation on four boundary positions

A two-colour partition of the palette gives a binary word along the
boundary. Mark two positions of each bit. A cut starting at the
specified turn must separate at least one of the marked pairs.
Switch the component of the first separated pair, choosing the
first pair whenever it is disconnected. This rule is reversible
because the entire graph of the chosen difference is unchanged.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {w : Word k}

structure Probe (k : ℕ) where
  mask : Fin k → Bool
  x : Fin k
  y : Fin k
  u : Fin k
  v : Fin k
  start : Fin k

abbrev Probe.Valid (d : Probe k) :=
  d.mask d.x = d.mask d.u ∧ d.mask d.y = d.mask d.v ∧ d.mask d.x ≠ d.mask d.y ∧
  d.mask d.start ≠ d.mask (d.start + 1) ∧
  ∀ j, j ≠ d.start → d.mask j ≠ d.mask (j + 1) →
    ¬ ((between d.start j d.x ↔ between d.start j d.u) ∧
       (between d.start j d.y ↔ between d.start j d.v))

def layer (a : Ink) (w : Word k) (i : Fin k) : Bool := decide (bit a (w i) = bit a (w 0))

def sign (x y : Ink) : ℤ := if x = y then 1 else -1

def value (d : Probe k) (a : Ink) (w : Word k) : ℤ :=
  if layer a w = d.mask then sign (w d.x) (w d.u) * sign (w d.y) (w d.v) else 0

def root (H : SimpleGraph W) (z : Fin k → W) (d : Probe k) (a : Ink) (p : W → Ink) :=
  if (Vertex.chains H p a).Reachable (z d.x) (z d.u) then z d.y else z d.x

def swap (H : SimpleGraph W) (z : Fin k → W) (d : Probe k) (a : Ink) (p : W → Ink) :=
  Vertex.flip H p a (root H z d a p)

variable {d : Probe k}

theorem layer_eq {i j : Fin k} :
    layer a w i = layer a w j ↔ bit a (w i) = bit a (w j) :=
  (show ∀ x y b : F2, decide (x = b) = decide (y = b) ↔ x = y by decide +kernel) _ _ _

theorem chains_eq (ok : Vertex.Proper H p) (r : W) :
    Vertex.chains H (Vertex.flip H p a r) a = Vertex.chains H p a := by
  ext i j
  exact and_congr_right (fun e => (Vertex.flip_at ok e).2.symm)

omit [NeZero k] in
theorem twice (ok : Vertex.Proper H p) :
    swap H z d a (swap H z d a p) = p := by
  let r := root H z d a p
  have eq : root H z d a (Vertex.flip H p a r) = r := by
    unfold root
    rw [chains_eq ok]
    rfl
  change Vertex.flip H (Vertex.flip H p a r) a (root H z d a (Vertex.flip H p a r)) = p
  rw [eq]
  funext i
  simp only [Vertex.flip,chains_eq ok]
  split <;> simp [add_assoc]

theorem same_bit (a x : Ink) : bit a (x+a) = bit a x := by
  revert a x
  decide +kernel

theorem same_layer (r : W) :
    layer a (Vertex.flip H p a r ∘ z) = layer a (p ∘ z) := by
  have eq (i : W) : bit a (Vertex.flip H p a r i) = bit a (p i) := by
    unfold Vertex.flip
    split <;> simp only [same_bit]
  funext i
  simp only [layer,Function.comp_apply,eq]

theorem separated (disk : Divides H z) (v : d.Valid) (m : layer a (p ∘ z) = d.mask)
    (link : (Vertex.chains H p a).Reachable (z d.x) (z d.u)) :
    ¬ (Vertex.chains H p a).Reachable (z d.y) (z d.v) := by
  intro link'
  unfold Probe.Valid at v
  rw [← m] at v
  obtain ⟨j,ne,t,s⟩ := disk p a d.start (fun e => v.2.2.2.1 (layer_eq.mpr e))
  exact v.2.2.2.2 j ne (fun e => t (layer_eq.mp e)) ⟨s.fixed link,s.fixed link'⟩

private theorem other {i j : W} (ne : bit a (p i) ≠ bit a (p j)) :
    Vertex.flip H p a i j = p j := by
  apply ite_eq_right
  intro walk
  rcases Vertex.two_colours walk with e|e
  · exact ne (congrArg (bit a) e.symm)
  exact ne (by rw [e,same_bit])

private theorem opposite {i j : W} (nz : a ≠ 0) (eq : bit a (p i) = bit a (p j))
    (apart : ¬ (Vertex.chains H p a).Reachable i j) :
    sign (Vertex.flip H p a i i) (Vertex.flip H p a i j) = -sign (p i) (p j) := by
  rw [Vertex.flip,Vertex.flip,ite_eq_left Reachable.rfl,ite_eq_right apart]
  exact (show ∀ x y a : Ink, a ≠ 0 → bit a x = bit a y →
    sign (x+a) y = -sign x y by decide +kernel) _ _ _ nz eq

theorem negate (disk : Divides H z) (v : d.Valid) (nz : a ≠ 0) :
    value d a (swap H z d a p ∘ z) = -value d a (p ∘ z) := by
  unfold value swap
  rw [same_layer]
  by_cases m : layer a (p ∘ z) = d.mask
  · have eq (i j) : d.mask i = d.mask j ↔ bit a (p (z i)) = bit a (p (z j)) := by
      rw [← m]
      exact layer_eq
    have xu := (eq _ _).mp v.1
    have yv := (eq _ _).mp v.2.1
    have xy : bit a (p (z d.x)) ≠ bit a (p (z d.y)) := mt (eq _ _).mpr v.2.2.1
    simp only [m,ite_true,Function.comp_apply,root]
    split_ifs with link
    · rw [opposite nz yv (separated disk v m link),other xy.symm,
        other (show bit a (p (z d.y)) ≠ bit a (p (z d.u)) by rw [← xu]; exact xy.symm),mul_neg]
    rw [opposite nz xu link,other xy,
      other (show bit a (p (z d.x)) ≠ bit a (p (z d.v)) by rw [← yv]; exact xy),neg_mul]
  simp [m]

/-- Every closed collection of colourings cancels separately, including one Kempe class. -/
theorem cancel (disk : Divides H z) (v : d.Valid) (nz : a ≠ 0) (S : Finset (W → Ink))
    (good : ∀ p ∈ S, Vertex.Proper H p)
    (closed : ∀ p ∈ S, ∀ q, Vertex.Step H p q → q ∈ S) :
    ∑ p ∈ S, value d a (p ∘ z) = 0 := by
  apply Finset.sum_involution (fun p _ => swap H z d a p)
  · intro p _
    rw [negate disk v nz]
    omega
  · intro p _ ne e
    have h := negate (p := p) disk v nz
    rw [e] at h
    omega
  · exact fun p hp => closed p hp _ ⟨a,nz,_,rfl⟩
  exact fun p hp => twice (good p hp)

end
end FourColor.Augment.Local.Port.Dual.Moment
