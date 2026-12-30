import MettapediaFourColor.LocalPortRibbonLink

/-!
# Extending arbitrary boundary values over the triangles avoiding one colour
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Blink
variable {W : Type} {G : SimpleGraph W} {x y i j u v r s t : W} {p q l : W → Ink}
  {a b c d k : Ink} {z : Fin 5 → W} {n : ℕ}


variable {A : Type*} [AddCommGroup A] {M : W → Prop} {f g : W → A}
  {l' : W → Ink}

/-- A linear constraint at every unmarked triangle. -/
def TriangleSums (H : SimpleGraph W) (M : W → Prop) (f : W → A) : Prop :=
  ∀ ⦃i j t⦄, H.Adj i j → H.Adj j t → H.Adj t i →
    ¬ M i → ¬ M j → ¬ M t → f i + f j + f t = 0

theorem TriangleSums.add (a : TriangleSums G M f) (b : TriangleSums G M g) :
    TriangleSums G M (fun i => f i + g i) := by
  intro i j t ij jt ti u v w
  exact (show f i + g i + (f j + g j) + (f t + g t) =
    (f i + f j + f t) + (g i + g j + g t) by abel).trans
    (by rw [a ij jt ti u v w,b ij jt ti u v w,zero_add])

theorem TriangleSums.sub (a : TriangleSums G M f) (b : TriangleSums G M g) :
    TriangleSums G M (fun i => f i - g i) := by
  intro i j t ij jt ti u v w
  exact (show f i - g i + (f j - g j) + (f t - g t) =
    (f i + f j + f t) - (g i + g j + g t) by abel).trans
    (by rw [a ij jt ti u v w,b ij jt ti u v w,sub_self])

def flag (c : Ink) (h : A) (p : W → Ink) (u : W) := if p u = c then h else 0

theorem once (ok : Vertex.Proper G p) (keep : ∀ i, p i = k ↔ M i)
    (ck : c ≠ k) (h : A) (ij : G.Adj i j) (jt : G.Adj j t) (ti : G.Adj t i)
    (u : ¬ M i) (v : ¬ M j) (w : ¬ M t) :
    flag c h p i + flag c h p j + flag c h p t = h := by
  have n : Names (p i) (p j) (p t) k :=
    ⟨ok ij,ok ti.symm,fun e => u ((keep _).mp e),ok jt,fun e => v ((keep _).mp e),
      fun e => w ((keep _).mp e)⟩
  rcases n.cover c with rfl|rfl|rfl|e
  · simp [flag,n.ab.symm,n.ac.symm]
  · simp [flag,n.ab,n.bc.symm]
  · simp [flag,n.ac,n.bc]
  exact (ck e).elim

theorem balance (hp : Vertex.Proper G p) (hq : Vertex.Proper G q)
    (pk : ∀ i, p i = k ↔ M i) (qk : ∀ i, q i = k ↔ M i)
    (ak : a ≠ k) (bk : b ≠ k) (h : A) :
    TriangleSums G M (fun i => flag a h p i - flag b h q i) := by
  intro i j t ij jt ti u v w
  rw [sub_add_sub_comm,sub_add_sub_comm,
    once hp pk ak h ij jt ti u v w,once hq qk bk h ij jt ti u v w,sub_self]

/-- Every assignment, in any additive abelian group, extends from
the four visible sites if the two-switch repair fails. -/
def Independent (H : SimpleGraph W) (M : W → Prop) (z : Fin 5 → W) (A : Type*) [AddCommGroup A] :=
  ∀ u a b v : A, ∃ f : W → A, TriangleSums H M f ∧
    f (z 1) = u ∧ f (z 2) = a ∧ f (z 3) = b ∧ f (z 4) = v

theorem Three.lift (t : Three G x z p q l l') (ok : Vertex.Proper (holeAt G x) p)
    (d : Ring G x z) (one : ∀ i : Fin 5, p (z i) = p (z 0) → i = 0) :
    Independent (holeAt G x) (fun u => p u = p (z 0)) z A := by
  intro u a b v
  have ne (i : Fin 5) (m : i ≠ 0) : q (z i) ≠ p (z 0) :=
    fun e => m (one _ ((t.center.fixed _).mp e))
  have eq (i : Fin 5) : q (z i) ≠ q (z (i+1)) :=
    t.center.ok ok ⟨(d.center _).ne.symm,(d.center _).ne.symm,d.rim i⟩
  have ab : q (z 1) ≠ q (z 2) := eq 1
  have bc : q (z 2) ≠ q (z 3) := eq 2
  have mid : q (z 4) = q (z 1) := t.middle.symm
  have ca : q (z 3) ≠ q (z 1) := fun h => eq 3 (h.trans t.middle)
  have f := t.center.ok ok
  have c := t.center.fixed
  have core := (balance f f c c (ne 2 (by decide)) (ne 1 (by decide)) a).add
    (balance f f c c (ne 3 (by decide)) (ne 1 (by decide)) b)
  have first := balance (t.first.ok ok) f t.first.fixed c (ne 3 (by decide)) (ne 3 (by decide))
    (u + a + b)
  have last := balance (t.last.ok ok) f t.last.fixed c (ne 2 (by decide)) (ne 2 (by decide))
    (v + a + b)
  have kl : l (z 1) = q (z 3) := t.left.trans (t.keepLeft 3 (by decide))
  have kr : l' (z 4) = q (z 2) := t.right.symm.trans (t.keepRight 2 (by decide))
  refine ⟨_,(core.add first).add last,?_,?_,?_,?_⟩
  · simp only [flag,kl,t.keepRight 1 (by decide),ab,ca.symm,ite_true,
      sub_self,add_zero]
    abel_nf
    simp
  · simp [flag,t.keepLeft 2 (by decide),t.keepRight 2 (by decide),ab.symm,bc]
  · simp [flag,t.keepLeft 3 (by decide),t.keepRight 3 (by decide),bc.symm,ca]
  simp only [flag,kr,t.keepLeft 4 (by decide),mid,ab,ca.symm,ite_true,
    sub_self,add_zero]
  abel_nf
  simp

theorem short (d : Disk G x z) (ok : Vertex.Proper (holeAt G x) p)
    (one : ∀ i : Fin 5, p (z i) = p (z 0) → i = 0)
    (obstruction : ¬ Independent (holeAt G x) (fun u => p u = p (z 0)) z A) :
    Finish G x 2 p := by
  by_contra no
  obtain ⟨_,_,_,w⟩ := supply d ok one no
  exact obstruction (w.lift ok d.toRing one)

end
end FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
