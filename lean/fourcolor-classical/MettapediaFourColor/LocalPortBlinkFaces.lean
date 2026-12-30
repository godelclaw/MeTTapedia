import MettapediaFourColor.LocalPortTallyEqual
import MettapediaFourColor.LocalPortTallyGauge

/-!
# The two exterior choices at each edge of a five-cycle
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}

/-- The vertex is the third corner on the side away from the missing centre. -/
structure Tip (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (i : Fin 5) (u : W) : Prop where
  off : u ≠ x
  near : G.Adj u (z i)
  far : G.Adj u (z (i + 1))

theorem Tip.moved (h : Tip G x z i u) : Tip G x (turn z) (i + 2) u := by
  refine ⟨h.off,?_,?_⟩
  · simpa only [turn,add_assoc,show (2 : Fin 5) + 3 = 0 by rfl,add_zero] using h.near
  · unfold turn
    rw [add_right_comm i 2 1]
    simpa only [add_assoc,show (2 : Fin 5) + 3 = 0 by rfl,add_zero] using h.far

def light (a b c d : Ink) := ![c,d,b,a,b]
def dark (_a b c d : Ink) := ![d,c,d,b,c]

theorem separated (h : Names a b c d) (j : Fin 5) :
    light a b c d j ≠ dark a b c d j := by
  fin_cases j
  exacts [h.cd,h.cd.symm,h.bd,h.ab,h.bc]

theorem choice (h : Names a b c d) (j : Fin 5) (v : Ink)
    (l : v ≠ row a b c d j) (r : v ≠ row a b c d (j + 1)) :
    v = light a b c d j ∨ v = dark a b c d j := by
  fin_cases j <;> rcases h.cover v with rfl|rfl|rfl|rfl <;>
    first | exact (l rfl).elim | exact (r rfl).elim | exact .inl rfl | exact .inr rfl

theorem Tip.read (h : Tip G x z i u) (k : Ring G x z)
    (f : Vertex.Proper (holeAt G x) p) (e : Readout p z a b c d) :
    p u = light a b c d i ∨ p u = dark a b c d i := by
  apply choice e.toNames
  · rw [← (readout.mp e).2]
    exact f ⟨h.off,(k.center _).ne.symm,h.near⟩
  · rw [← (readout.mp e).2]
    exact f ⟨h.off,(k.center _).ne.symm,h.far⟩

theorem opposed (k : p u = light a b c d i ∨ p u = dark a b c d i)
    (l : q u = light c d b a (i + 2) ∨ q u = dark c d b a (i + 2))
    (h : Names a b c d) (b' : q u = b ↔ p u = b) (d' : q u = d ↔ p u = d) :
    (q u = light c d b a (i + 2) ↔ p u = dark a b c d i) ∧
    (q u = dark c d b a (i + 2) ↔ p u = light a b c d i) := by
  have change : (q u = light c d b a (i + 2) ↔ p u = dark a b c d i) := by
    fin_cases i
    · exact d'
    · change q u = c ↔ p u = c
      change p u = d ∨ p u = c at k
      change q u = c ∨ q u = d at l
      exact ⟨fun e => k.resolve_left (fun f => h.cd (e.symm.trans (d'.mpr f))),
        fun e => l.resolve_right (fun f => h.cd (e.symm.trans (d'.mp f)))⟩
    · exact d'
    · exact b'
    · change q u = a ↔ p u = c
      change p u = b ∨ p u = c at k
      change q u = a ∨ q u = b at l
      exact ⟨fun e => k.resolve_left (fun f => h.ab (e.symm.trans (b'.mpr f))),
        fun e => l.resolve_right (fun f => h.bc ((b'.mp f).symm.trans e))⟩
  refine ⟨change,?_⟩
  have s := separated h i
  have t := separated h.cdab.abdc (i + 2)
  exact ⟨fun e => k.resolve_right (fun f => t ((change.mpr f).symm.trans e)),
    fun e => l.resolve_left (fun f => s (e.symm.trans (change.mp f)))⟩

/-! ## Five rotations change all the outer corners together -/

def shift (i : Fin 5) := i + 2

theorem shift_five (j : Fin 5) : shift (shift (shift (shift (shift j)))) = j := by
  fin_cases j <;> rfl

def step (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (a b c d : Ink) (p q : W → Ink) :=
  ∀ (i : Fin 5) (u : W), Tip G x z i u →
    (q u = light c d b a (shift i) ↔ p u = dark a b c d i) ∧
    (q u = dark c d b a (shift i) ↔ p u = light a b c d i)

def fly (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (a b c d : Ink) :=
  rotor G x (turn (turn (turn (turn z)))) a c ∘
  rotor G x (turn (turn (turn z))) d a ∘
  rotor G x (turn (turn z)) b d ∘
  rotor G x (turn z) c b ∘ rotor G x z a c

theorem fly_inj (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (a b c d : Ink) :
    Function.Injective (fly G x z a b c d) := by
  unfold fly
  repeat' first | exact (return_rotor G x _ _ _).injective | apply Function.Injective.comp

def inverted (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (a b c d : Ink) (p q : W → Ink) :=
  ∀ (i : Fin 5) (u : W), Tip G x z i u →
    (q u = light c d b a i ↔ p u = dark a b c d i) ∧
    (q u = dark c d b a i ↔ p u = light a b c d i)

/-! ## One shared permutation of the fields over each fixed rim -/

/-- The witness keeps the centre and the entire rim, and changes
every third corner at once. -/
structure Return (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (p q : W → Ink) : Prop where
  center : q x = p x
  border : ∀ i, q (z i) = p (z i)
  tips : ∀ i u, Tip G x z i u → q u ≠ p u

theorem light_perm (r : Equiv.Perm Ink) :
    r (light a b c d i) = light (r a) (r b) (r c) (r d) i := by
  fin_cases i <;> rfl

theorem dark_perm (r : Equiv.Perm Ink) :
    r (dark a b c d i) = dark (r a) (r b) (r c) (r d) i := by
  fin_cases i <;> rfl

theorem opposite (m : Names a b c d) (r : Equiv.Perm Ink)
    (e1 : r c = a) (e2 : r d = b) (e3 : r b = c) (e4 : r a = d)
    (e : p u = light a b c d i ∨ p u = dark a b c d i)
    (k : inverted G x z a b c d p q) (w : Tip G x z i u) :
    change x r t q u ≠ p u := by
  have h := k i u w
  rw [change,Function.update_of_ne w.off,Function.comp_apply]
  rcases e with l|l
  · rw [h.2.mpr l,dark_perm,e1,e2,e3,e4,l]
    exact (separated m i).symm
  · rw [h.1.mpr l,light_perm,e1,e2,e3,e4,l]
    exact separated m i

theorem Return.back {j : Fin 5} (r : Return G x (start z j) p q) :
    Return G x z p q := by
  refine ⟨r.center,fun i => ?_,fun i u w => ?_⟩
  · simpa [start] using r.border (i-j)
  apply r.tips (i-j)
  refine ⟨w.off,?_,?_⟩
  · simpa [start] using w.near
  unfold start
  rw [← add_assoc,add_sub_cancel]
  exact w.far

end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
