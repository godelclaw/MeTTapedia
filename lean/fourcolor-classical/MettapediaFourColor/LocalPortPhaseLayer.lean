import MettapediaFourColor.LocalPortPhaseChord

/-!
# The cost of two changes of direction

A first round may add a to any even subgraph and a second round may
add b to any even subgraph. No bound on size or connectedness enters.
In a completed field, look at its matching of b-edges. Exactly those
edges of this matching that started at zero or a were intermediate
zeros. Conversely, two disjoint perfect matchings supply a completion
with precisely this intermediate set.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K M N : SimpleGraph V} {a b : Ink} {f h t : Sym2 V → Ink}
  {x y : V}

def Sound (K : SimpleGraph V) (t : Sym2 V → Ink) :=
  Boundary K t 0 ∧ ∀ ⦃i j⦄, K.Adj i j → t s(i, j) ≠ 0

def Layer (K : SimpleGraph V) (a : Ink) (f h : Sym2 V → Ink) :=
  Boundary K h 0 ∧ ∀ ⦃i j⦄, K.Adj i j → Bit a (f s(i, j) + h s(i, j))

def Ready (K M : SimpleGraph V) :=
  Local.Full K M ∧ ∃ N, Local.Full K N ∧ ∀ i j, M.Adj i j → ¬N.Adj i j

theorem layer_edges (s : Boundary K f 0) :
    Layer K a f h ↔ Boundary K (f+h) 0 ∧
      ∀ ⦃i j⦄, K.Adj i j → Bit a ((f+h) s(i, j)) := by
  constructor
  · intro l
    exact ⟨by simpa only [zero_add] using s.add l.1,l.2⟩
  rintro ⟨l,r⟩
  have eq : f + f = 0 := funext fun _ => ink_twice _
  exact ⟨by simpa only [← add_assoc,eq,zero_add] using s.add l,r⟩

theorem intermediate (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b)
    (l : Layer K a f h) (r : Layer K b h t) (ok : Sound K t) (e : K.Adj x y) :
    h s(x, y) = 0 ↔ Bit a (f s(x, y)) ∧ (inkPair K t b).Adj x y := by
  have local_rule : ∀ a b i j k : Ink, a ≠ 0 → b ≠ 0 → a ≠ b →
      Bit a (i+j) → Bit b (j+k) → k ≠ 0 → (j = 0 ↔ Bit a i ∧ k = b) := by
    unfold Bit
    decide +kernel
  rw [local_rule a b _ _ _ na nb d (l.2 e) (r.2 e) (ok.2 e)]
  simp [inkPair,e,ok.2 e]

def part (a b c : Ink) : Ink := if c = 0 ∨ c = a then 0 else b

theorem project (s : Boundary K f 0) (a b : Ink) (na : a ≠ 0) :
    Boundary K (fun e => part a b (f e)) 0 := by
  intro i j k l ij ik il jk jl kl
  have local_rule : ∀ a b x y z : Ink, a ≠ 0 → x + (y + z) = 0 →
      part a b x + (part a b y + part a b z) = 0 := by
    unfold part
    decide +kernel
  exact local_rule _ _ _ _ _ (by assumption) (s i j k l ij ik il jk jl kl)

def midway (M : SimpleGraph V) (a b : Ink) (f : Sym2 V → Ink) :=
  inkOff M a + fun e => part a b (f e)

def target (M N : SimpleGraph V) (a b : Ink) := inkOff M a + inkOff N b

variable [Fintype V] [DecidableRel K.Adj]

theorem Sound.full (ok : Sound K t) (g : Geometry K) (z : b ≠ 0) :
    Local.Full K (inkPair K t b) := by
  refine ⟨⟨fun _ _ h => h.1,?_⟩,?_⟩
  · intro i j k u v
    by_contra ne
    obtain ⟨l,lj,lk,all⟩ := last_neighbor g u.1 v.1 ne
    have e := (all l).mpr (.inr (.inl rfl))
    have s := ok.1 i l j k e u.1 v.1 lj lk ne
    rw [u.2.resolve_left (ok.2 u.1),v.2.resolve_left (ok.2 v.1),ink_twice,add_zero] at s
    exact ok.2 e s
  intro i
  obtain ⟨j,k,l,ij,ik,il,jk,jl,kl⟩ := three_at g i
  have used : ∀ b x y z : Ink, b ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 →
      x + (y + z) = 0 → x = b ∨ y = b ∨ z = b := by decide +kernel
  rcases used _ _ _ _ z (ok.2 ij) (ok.2 ik) (ok.2 il) (ok.1 i j k l ij ik il jk jl kl)
    with e|e|e
  · exact ⟨_,ij,.inr e⟩
  · exact ⟨_,ik,.inr e⟩
  exact ⟨_,il,.inr e⟩

theorem Sound.ready (ok : Sound K t) (g : Geometry K)
    (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b) : Ready K (inkPair K t b) := by
  refine ⟨ok.full g nb,_,ok.full g na,?_⟩
  intro i j e p
  exact d ((p.2.resolve_left (ok.2 p.1)).symm.trans (e.2.resolve_left (ok.2 e.1)))

theorem build (g : Geometry K) (s : Boundary K f 0)
    (na : a ≠ 0) (nb : b ≠ 0) (d : a ≠ b)
    (m : Local.Full K M) (n : Local.Full K N) (off : ∀ i j, M.Adj i j → ¬N.Adj i j) :
    Layer K a f (midway M a b f) ∧
    Layer K b (midway M a b f) (target M N a b) ∧ Sound K (target M N a b) ∧
    inkPair K (target M N a b) b = M := by
  have c : Boundary K (target M N a b) 0 := by
    simpa only [target,zero_add] using (m.off g a).add (n.off g b)
  have change₁ : ∀ a b x : Ink, a ≠ 0 → b ≠ 0 → a ≠ b →
      Bit a (x+(0+part a b x)) ∧ Bit a (x+(a+part a b x)) := by
    unfold part Bit
    decide +kernel
  have change₂ : ∀ a b x w : Ink, Bit b (w+part a b x + (w+0)) ∧
      Bit b (w+part a b x + (w+b)) := by
    unfold part Bit
    decide +kernel
  refine ⟨⟨?_,?_⟩,⟨c,?_⟩,⟨c,?_⟩,?_⟩
  · simpa only [midway,zero_add] using (m.off g a).add (project s a b na)
  · intro i j _
    simp only [midway,Pi.add_apply,inkOff]
    split
    · exact (change₁ _ _ _ na nb d).1
    exact (change₁ _ _ _ na nb d).2
  · intro i j _
    simp only [midway,target,Pi.add_apply,inkOff]
    split <;> split <;> first | exact (change₂ ..).1 | exact (change₂ ..).2
  · intro i j _
    simp only [target,Pi.add_apply,inkOff,mem_edgeSet]
    by_cases h : M.Adj i j
    · simpa [h,off _ _ h] using nb
    rw [ite_eq_right h]
    split <;> simp [ink_zero,na,d]
  ext i j
  simp only [inkPair,target,Pi.add_apply,inkOff,mem_edgeSet]
  by_cases h : M.Adj i j
  · simp [h,off _ _ h,m.sub h]
  rw [ite_eq_right h]
  split <;> simp [h,ink_zero,na,d]

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
