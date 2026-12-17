import MettapediaFourColor.LocalShadowBit

/-!
# Three Kempe switches are necessary and sufficient on the punctured net

The lower bound allows arbitrary permutations of the palette and any
changes inside a single pair of colours at a time. It does not need
valid intermediate colourings. For the upper bound each change uses
one whole bichromatic component. In this example each component has
a spanning path.
-/
namespace FourColor.Augment.Local.Shadow

def Stroke (c e : ℕ → Dye) : Prop :=
  ∃ (a b : Dye) (p : Equiv.Perm Dye), ∀ v, outside v →
    e v = p (c v) ∨ c v = a ∧ e v = p b ∨ c v = b ∧ e v = p a

theorem same_bit {c e : ℕ → Dye} {a b : Dye} {p : Equiv.Perm Dye}
    (t : ∀ v, outside v →
      e v = p (c v) ∨ c v = a ∧ e v = p b ∨ c v = b ∧ e v = p a)
    (f : Dye → Bool) (eq : f a = f b) (v : ℕ) (u : outside v) :
    f (c v) = f (p.symm (e v)) := by
  rcases t v u with q|⟨r,q⟩|⟨r,q⟩
  · rw [q,Equiv.symm_apply_apply]
  · rw [r,q,Equiv.symm_apply_apply,eq]
  · rw [r,q,Equiv.symm_apply_apply,eq]

def bit (s : Fin 16) (x : Dye) := s.val.testBit x.val

theorem pair_bit : ∀ a b i j : Dye, ∃ s : Fin 16, bit s a = bit s b ∧
    bit s i = bit s j ∧ ∃ x y, bit s x ≠ bit s y := by decide +kernel

theorem two_impossible {w c : ℕ → Dye} (a : Stroke old w)
    (b : Stroke w c) (col : Colours c E) : False := by
  obtain ⟨r,s,p,t⟩ := a
  obtain ⟨i,j,q,u⟩ := b
  obtain ⟨v,e,f,x,y,n⟩ := pair_bit r s (p.symm i) (p.symm j)
  let g := bit v ∘ p.symm
  apply n
  apply no_bit col (bit v) (g ∘ q.symm) _ x y
  intro z h
  exact (same_bit t _ e _ h).trans (same_bit u g f _ h)

def disk := E.filter fun e => e.1 != 0 && e.2 != 0

def uses (c : ℕ → Dye) (a b : Dye) (x : ℕ) : Prop := c x = a ∨ c x = b

instance (c : ℕ → Dye) (a b : Dye) (x : ℕ) : Decidable (uses c a b x) := by
  unfold uses; infer_instance

def swap (c : ℕ → Dye) (a b : Dye) (s : List ℕ) (x : ℕ) : Dye :=
  if x ∈ s then (if c x = a then b else a) else c x

/-- A spanning path plus closure under every edge of the two-colour
subgraph witnesses exactly one component. -/
def component (c : ℕ → Dye) (a b : Dye) (s : List ℕ) : Bool :=
  a != b && !s.isEmpty &&
  s.all (fun v => decide (outside v ∧ uses c a b v)) &&
  (s.zip s.tail).all (fun e => joined disk e.1 e.2) &&
  disk.all fun e =>
    if uses c a b e.1 ∧ uses c a b e.2 then
      s.contains e.1 == s.contains e.2
    else true

def one := [2,3,4,11,12,6]
def two := [1,2,8]
def three := [2,7,13,16,10,9]
def c₁ := swap old 0 3 one
def c₂ := swap c₁ 0 2 two
def c₃ := swap c₂ 1 2 three
def finish (x : ℕ) := if x = 0 then 2 else c₃ x

theorem three_suffice :
    Colours old disk ∧ component old 0 3 one ∧
    Colours c₁ disk ∧ component c₁ 0 2 two ∧
    Colours c₂ disk ∧ component c₂ 1 2 three ∧ Colours finish E := by
  decide +kernel

end FourColor.Augment.Local.Shadow
