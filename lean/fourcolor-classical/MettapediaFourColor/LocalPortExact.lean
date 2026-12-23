import MettapediaFourColor.LocalPortSweep

/-!
# Exact effect of one stage, for arbitrary disk size

The visible data are the word and the matching of its turns at a
chosen difference. A legal mask determines the whole boundary word
after switching. Every such mask is realizable and every sequence of
whole switches at that difference comes from such a mask.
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

structure Diagram (w : Word k) (a : Ink) (m : Fin k → Fin k) : Prop where
  inv : Function.Involutive m
  moved : ∀ i, m i ≠ i ↔ Turn w a i
  reversed : ∀ i, m i ≠ i → bit a (w i) ≠ bit a (w (m i))
  nested : ∀ i l, m i ≠ i → m l ≠ l → i ≠ l → m i ≠ l →
    (between i (m i) l ↔ between i (m i) (m l))

def Selects (m : Fin k → Fin k) (t : Fin k → F2) :=
  ∀ i, (changes t i → m i ≠ i) ∧ (changes t i ↔ changes t (m i))

def Reads (H : SimpleGraph W) (p : W → Ink) (a : Ink) (z : Fin k → W) (m : Fin k → Fin k) :=
  Diagram (p ∘ z) a m ∧ ∀ i j, Pair H p a z i j ↔ m i = j ∧ i ≠ j

variable {m : Fin k → Fin k} {t : Fin k → F2}

theorem Reads.selects (read : Reads H p a z m) :
    Selects m t ↔ Allows H p a z t := by
  constructor
  · intro s
    refine ⟨fun i e => (read.1.moved i).mp ((s i).1 e),?_⟩
    intro i j e
    rw [← ((read.2 i j).mp e).1]
    exact (s i).2
  intro u i
  refine ⟨fun e => (read.1.moved i).mpr (u.active i e),?_⟩
  by_cases same : m i = i
  · rw [same]
  exact u.both _ _ ((read.2 _ _).mpr ⟨rfl,Ne.symm same⟩)

theorem Reads.unique (e : Reads H p a z m) {n : Fin k → Fin k}
    (f : Reads H p a z n) : m = n := by
  funext i
  by_cases active : m i ≠ i
  · have pair := (e.2 i (m i)).mpr ⟨rfl,active.symm⟩
    exact ((f.2 _ _).mp pair).1.symm
  have off : m i = i := not_not.mp active
  have also : n i = i := not_not.mp (mt (fun u => (e.1.moved i).mpr ((f.1.moved i).mp u)) active)
  exact off.trans also.symm

theorem read (disk : PlanarCuts H z) : ∃! m, Reads H p a z m := by
  obtain ⟨m,inv,moves,pairs⟩ := disk.matching (p := p) (a := a)
  have pick (i) (hi : m i ≠ i) := (pairs i (m i)).mpr ⟨rfl,hi.symm⟩
  have e : Reads H p a z m :=
    ⟨⟨inv,moves,fun i h => disk.direction (pick i h),
      fun i l h k => disk.noncrossing (pick i h) (pick l k)⟩,pairs⟩
  exact ⟨m,e,fun _ f => f.unique e⟩

omit [NeZero k] in
theorem paint_inj (nz : a ≠ 0) {f g : W → F2} (eq : paint p a f = paint p a g) : f = g := by
  funext x
  exact (show ∀ x a : Ink, ∀ v w : F2, a ≠ 0 →
    (if v = 0 then x else x+a) = (if w = 0 then x else x+a) → v = w
    by decide +kernel) _ _ _ _ nz (congrFun eq x)

variable [Finite W]

theorem exact_mask (disk : PlanarCuts H z) (ok : Vertex.Proper H p) (nz : a ≠ 0)
    (diagram : Reads H p a z m) :
    Selects m t ↔ ∃ q, sweep H a p q ∧ q ∘ z = paint (p ∘ z) a t := by
  rw [diagram.selects,disk.allows_iff]
  constructor
  · rintro ⟨b,flat,rfl⟩
    exact ⟨_,flat.run ok nz,rfl⟩
  rintro ⟨q,path,e⟩
  obtain ⟨b,flat,rfl⟩ := path.read ok nz
  exact ⟨b,flat,paint_inj (p := p ∘ z) nz e⟩

theorem exact_word (disk : PlanarCuts H z) (ok : Vertex.Proper H p) (nz : a ≠ 0)
    (diagram : Reads H p a z m) (w : Word k) :
    (∃ t, Selects m t ∧ paint (p ∘ z) a t = w) ↔ ∃ q, sweep H a p q ∧ q ∘ z = w := by
  constructor
  · rintro ⟨t,mask,rfl⟩
    exact (exact_mask disk ok nz diagram).mp mask
  rintro ⟨q,path,rfl⟩
  obtain ⟨b,flat,rfl⟩ := path.read ok nz
  exact ⟨b ∘ z,diagram.selects.mpr (disk.restrict flat),rfl⟩

end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
