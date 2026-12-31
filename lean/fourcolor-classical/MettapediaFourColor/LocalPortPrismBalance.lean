import MettapediaFourColor.LocalPortPrism

/-!
# From a fixed Klein sum to an integer identity

Colour any set of rim edges black. If their total increment stays
fixed through one round then each arc returns to its own edge colour.
The projected jumps at paired ends cancel as integers.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
variable {s : Fin n → Bool}

def total (s : Fin n → Bool) (v : Fin n → Ink) : Ink := ∑ i, if s i then v i else 0

def Fixed (H : SimpleGraph W) (z : Fin n → W) (p : W → Ink) (s : Fin n → Bool) (l : ℕ) :=
  ∀ q, Rounds H l p q → total s (gap z q) = total s (gap z p)

omit [NeZero n] in
theorem same_pair {v : Fin n → Ink} (ij : i ≠ j) (nz : a ≠ 0)
    (keep : total s (togglePair v a i j) = total s v) : s i = s j := by
  have add : total s (togglePair v a i j) =
      total s v + ((if s i then a else 0) + (if s j then a else 0)) := by
    have term (t : Fin n) : (if s t then togglePair v a i j t else 0) =
        (if s t then v t else 0) +
        ((if t = i then (if s i then a else 0) else 0) +
         (if t = j then (if s j then a else 0) else 0)) := by
      by_cases ti : t = i
      · subst t; cases hi : s i <;> simp [togglePair,ij]
      by_cases tj : t = j
      · subst t; cases hj : s j <;> simp [togglePair,ti]
      simp [togglePair,ti,tj]
    unfold total
    simp_rw [term,Finset.sum_add_distrib]
    simp
  rw [add,add_eq_left] at keep
  cases hi : s i <;> cases hj : s j <;> simp_all

def height (b : F2) : ℤ := if b = 0 then 0 else 1

def jump (s : Fin n → Bool) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
  if s i then v (i+1) - v i else 0

def layer (a : Ink) (w : Word n) (i : Fin n) := height (bit a (w i))

variable [Finite W]

theorem Fixed.respect {l} (stable : Fixed H z p s (l + 1)) (disk : PlanarCuts H z)
    (ok : Vertex.Proper H p) (nz : a ≠ 0) {m} (read : PlanarCuts.Reads H p a z m)
    (i) : s i = s (m i) := by
  by_cases same : m i = i
  · rw [same]
  obtain ⟨q,path,h⟩ := request disk ok nz read ((read.1.moved i).mp same)
  exact same_pair (Ne.symm same) nz (by rw [← h]; exact stable _ (path.mono (by omega)))

theorem Fixed.balance {l} (stable : Fixed H z p s (l + 1)) (disk : PlanarCuts H z)
    (ok : Vertex.Proper H p) (nz : a ≠ 0) : ∑ i, jump s (layer a (p ∘ z)) i = 0 := by
  obtain ⟨m,read,_⟩ := disk.read (p := p) (a := a)
  let t := jump s (layer a (p ∘ z))
  have neg (i) : t i = - t (m i) := by
    have labels := stable.respect disk ok nz read i
    by_cases same : m i = i
    · have h := not_not.mp (mt (read.1.moved i).mpr (not_not.mpr same))
      simp only [t,jump,layer,same,h,sub_self,ite_self,neg_zero]
    have right : m (m i) ≠ m i := by rw [read.1.inv i]; exact Ne.symm same
    have j1 := (read.1.moved i).mp same
    have j2 := (read.1.moved _).mp right
    have diff := read.1.reversed i same
    unfold t jump layer
    rw [labels]
    split
    · exact (show ∀ x y u v : F2, x ≠ y → u ≠ v → x ≠ u →
        height y - height x = -(height v - height u) by decide +kernel) _ _ _ _ j1 j2 diff
    simp
  have eq : ∑ i, t i = ∑ i, -t i :=
    Fintype.sum_equiv (Equiv.ofBijective m read.1.inv.bijective) t (fun i => -t i) neg
  rw [Finset.sum_neg_distrib] at eq
  change ∑ i, t i = 0
  omega

omit [Finite W] in
theorem Fixed.next {l} (stable : Fixed H z p s (l + 1)) (path : Rounds H 1 p q) :
    Fixed H z q s l := by
  intro r step
  exact (stable _ (path.trans step)).trans (stable _ (path.mono (by omega))).symm

end
end FourColor.Augment.Local.Port.Dual.Prism
