import MettapediaFourColor.LocalPortCubeFour

/-!
# A missing old and new edge-name pair is exactly a two-phase opportunity
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

variable {r : W → Ink} {a b : Ink}

/-- A missing entry in the three by three table of old and new names. -/
def Omit (H : SimpleGraph W) (p q : W → Ink) (a b : Ink) :=
  ∀ ⦃i j⦄, H.Adj i j → name p i j = a → name q i j ≠ b

def Gap (H : SimpleGraph W) (p q : W → Ink) :=
  ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ Omit H p q a b

def Two (H : SimpleGraph W) (p q : W → Ink) :=
  ∃ a b r, Phase H p r a ∧ Phase H r q b

theorem omitted (ok : Vertex.Proper H p) (e : Phase H p r a) (f : Phase H r q b)
    (d : a ≠ b) : Omit H p q a b := by
  intro i j ij first last
  exact d (((e.edges ok ij).mp first).symm.trans ((f.edges e.2.1 ij).mpr last))

theorem gap (ok : Vertex.Proper H p) (path : Two H p q) : Gap H p q := by
  obtain ⟨a,b,r,e,f⟩ := path
  by_cases d : a = b
  · subst b
    obtain ⟨c,nz,ne⟩ := (show ∀ a : Ink, ∃ c : Ink, c ≠ 0 ∧ a ≠ c by decide +kernel) a
    refine ⟨a,c,e.1,nz,?_⟩
    intro i j ij first
    rw [(f.edges e.2.1 ij).mp ((e.edges ok ij).mp first)]
    exact ne
  exact ⟨a,b,e.1,f.1,omitted ok e f d⟩

/-- Keep the component orthogonal to the first shift from the old colour
and the component orthogonal to the second from the new colour. -/
def mix (a b x y : Ink) := if x = y ∨ x+b = y then x else x+a

theorem split (ok : Vertex.Proper H p) (finish : Vertex.Proper H q)
    (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b) (missing : Omit H p q a b) :
    ∃ r, Phase H p r a ∧ Phase H r q b := by
  let r := fun i => mix a b (p i) (q i)
  have proper : Vertex.Proper H r := by
    intro i j ij
    have test : ∀ a b x y u v : Ink, a ≠ 0 → b ≠ 0 → a ≠ b →
        x ≠ y → u ≠ v → (x+y = a → u+v ≠ b) → mix a b x u ≠ mix a b y v := by
      decide +kernel
    exact test _ _ _ _ _ _ na nb d (ok ij) (finish ij) (missing ij)
  refine ⟨r,⟨na,proper,?_⟩,nb,finish,?_⟩
  · intro j
    unfold r mix
    split <;> simp
  intro j
  exact (show ∀ a b x y : Ink, a ≠ 0 → b ≠ 0 → a ≠ b →
    mix a b x y = y ∨ mix a b x y + b = y by decide +kernel) _ _ _ _ na nb d

/-- The palette of the destination is free. If the empty cell is on
the diagonal, first rename its column off the diagonal. -/
theorem two_iff (ok : Vertex.Proper H p) :
    (∃ q, Two H p q ∧ Chamber.Fill (q ∘ z)) ↔
    (∃ q, Vertex.Proper H q ∧ Chamber.Fill (q ∘ z) ∧ Gap H p q) := by
  constructor
  · rintro ⟨q,h,f⟩
    refine ⟨q,?_,f,gap ok h⟩
    obtain ⟨_,_,_,_,e⟩ := h
    exact e.2.1
  rintro ⟨q,finish,f,a,b,na,nb,no⟩
  obtain ⟨i,nz,d⟩ := (show ∀ a b : Ink, b ≠ 0 → ∃ i,
    rename false i b ≠ 0 ∧ a ≠ rename false i b by decide +kernel) a b nb
  obtain ⟨proper,fill⟩ := relabel false i finish f
  refine ⟨_,⟨a,rename false i b,split ok proper na nz d ?_⟩,fill⟩
  intro j k jk e w
  have eq : rename false i (name q j k) = rename false i b := (linear false i _ _).trans w
  exact no jk e (injective false i eq)

end
end FourColor.Augment.Local.Port.Vertex.Cube
