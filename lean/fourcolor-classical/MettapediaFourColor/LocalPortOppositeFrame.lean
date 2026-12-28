import MettapediaFourColor.LocalPortOppositeWords
import MettapediaFourColor.LocalPortHingeTransmit

/-!
# Reading a joint opening on an actual graph

Once the hub is erased, a colouring is proper precisely when it
colours the octagon exterior properly and fits the three-vertex path.
Each of the two opposite spokes can be opened exactly when its colour
is unique at the hub. The two counts use the same exterior.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
open Triple (Rows path free common)
open Triangle.Frame (write writes)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {G : SimpleGraph W} {R : Data G} {h : W} {J Y : Fin 7 → W}
  {p q : W → Ink} {P : (W → Ink) → Prop}

abbrev rim (J Y : Fin 7 → W) : Fin 8 → W :=
  ![Y 3,Y 2,Y 1,Y 0,J 6,J 5,J 4,J 3]

abbrev spokes (J : Fin 7 → W) := Triple.outwards J
abbrev core (h : W) (J : Fin 7 → W) (i : W) :=
  Triangle.inside (J 2) (J 1) (J 0) i ∨ i = h
abbrev outer (G : SimpleGraph W) (h : W) (J : Fin 7 → W) := erase G (core h J)

variable (b : Rows R h J Y)
include b

theorem far (i : Fin 8) : ¬ core h J (rim J Y i) := by
  have clear (l) : ¬core h J (Y l) := by
    have d (k) : Y l ≠ J k := fun e => b.wheel.outer l (.inr (e.symm ▸ b.wheel.spoke k))
    exact fun e => e.elim (fun a => a.elim (d _) (fun c => c.elim (d _) (d _)))
      (fun a => b.wheel.outer l (.inl a))
  have sp (j : Fin 7) (large : 3 ≤ j.val) : ¬core h J (J j) :=
    fun e => e.elim (b.petalOff j large) (b.wheel.spoke j).symm.ne
  fin_cases i
  exacts [clear _,clear _,clear _,clear _,sp 6 (by decide),sp 5 (by decide),
    sp 4 (by decide),sp 3 (by decide)]

theorem frame (p : W → Ink) :
    Vertex.Proper (erase G (· = h)) p ↔
      Vertex.Proper (outer G h J) p ∧
        path (inner (p ∘ rim J Y) (p h)) (p (J 2)) (p (J 1)) (p (J 0)) := by
  have sp (i) := (b.wheel.spoke i).symm.ne
  have se (i) : Y i ≠ h := fun a => b.wheel.outer i (.inl a)
  have f := b.seven
  constructor
  · intro ok
    refine ⟨fun _ _ g => ok ⟨fun a => g.1 (.inr a),fun a => g.2.1 (.inr a),g.2.2⟩,
      ⟨ok ⟨sp 2,sp 3,?_⟩,ok ⟨sp 2,se 3,?_⟩,ok ⟨sp 2,se 2,?_⟩⟩,
      ⟨ok ⟨sp 1,sp 2,f.xy.symm⟩,ok ⟨sp 1,se 2,?_⟩,ok ⟨sp 1,se 1,?_⟩⟩,
      ok ⟨sp 0,sp 1,f.yu.symm⟩,ok ⟨sp 0,se 1,?_⟩,ok ⟨sp 0,se 0,?_⟩,ok ⟨sp 0,sp 6,?_⟩⟩
    all_goals simp [f.start,f.mid,f.stop,Triple.sites]
  rintro ⟨ext,⟨a,c,d⟩,⟨e,g,k⟩,l,m,n,t⟩
  have check {i j} (hi : Triangle.inside (J 2) (J 1) (J 0) i) (edge : G.Adj i j)
      (ne : j ≠ h) : p i ≠ p j := by
    rcases hi with rfl|rfl|rfl
    · rcases (f.start _).mp edge with rfl|rfl|rfl|rfl|rfl
      exacts [e.symm,False.elim (ne rfl),a,c,d]
    · rcases (f.mid _).mp edge with rfl|rfl|rfl|rfl|rfl
      exacts [e,l.symm,False.elim (ne rfl),g,k]
    rcases (f.stop _).mp edge with rfl|rfl|rfl|rfl|rfl
    exacts [l,False.elim (ne rfl),m,n,t]
  intro i j aj
  by_cases r : Triangle.inside (J 2) (J 1) (J 0) i
  · exact check r aj.2.2 aj.2.1
  by_cases s : Triangle.inside (J 2) (J 1) (J 0) j
  · exact (check s aj.2.2.symm aj.1).symm
  exact ext ⟨not_or.mpr ⟨r,aj.1⟩,not_or.mpr ⟨s,aj.2.1⟩,aj.2.2⟩

theorem unique (ok : Vertex.Proper (erase G (· = h)) p) {i : Fin 7} {j : Fin 8}
    (pair : (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 6)) :
    (∀ k, p (spokes J k) = p (spokes J i) → k = i) ↔
      free (inner (p ∘ rim J Y) (p h)) (p (J 2)) (p (J 1)) (p (J 0)) (p (rim J Y j)) := by
  have ne : p (J 4) ≠ p (J 5) := ok ⟨(b.wheel.spoke 4).symm.ne,
    (b.wheel.spoke 5).symm.ne,b.seven.vs⟩
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · constructor
    · intro u
      have m (k) (n : k ≠ (2 : Fin 7)) : p (spokes J 2) ≠ p (spokes J k) :=
        fun e => n (u k e.symm)
      exact ⟨m 4 (by decide),m 1 (by decide),m 5 (by decide),m 6 (by decide),m 0 (by decide)⟩
    rintro ⟨l,r,a,c,d⟩ k e
    fin_cases k
    exacts [(d e.symm).elim,(r e.symm).elim,rfl,(ne e).elim,(l e.symm).elim,
      (a e.symm).elim,(c e.symm).elim]
  constructor
  · intro u
    have m (k) (n : k ≠ (3 : Fin 7)) : p (spokes J 3) ≠ p (spokes J k) :=
      fun e => n (u k e.symm)
    exact ⟨m 4 (by decide),m 1 (by decide),m 5 (by decide),m 6 (by decide),m 0 (by decide)⟩
  rintro ⟨l,r,a,c,d⟩ k e
  fin_cases k
  exacts [(d e.symm).elim,(r e.symm).elim,(ne e.symm).elim,rfl,(l e.symm).elim,
    (a e.symm).elim,(c e.symm).elim]

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite
