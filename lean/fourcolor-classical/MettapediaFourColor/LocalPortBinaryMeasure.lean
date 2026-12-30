import MettapediaFourColor.LocalPortBinarySite

/-!
# Reading observables on all the surviving fields at once
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Restore
variable {K G : SimpleGraph W} {S T : Finset (W → Ink)} {z : Fin 6 → W} {w : Word 6}
  {x y t : W} {I : W → Prop}

/-- A distribution of actual assignments, with a single scale. -/
structure Profile (S : Finset (W → Ink)) (z : Fin 6 → W) (u : ℤ) : Prop where
  ok : ∀ p ∈ S, RimWord.Proper (p ∘ z)
  misses : ∀ p ∈ S, ¬ Chamber.Fill (p ∘ z)
  size : (S.card : ℤ) = 18 * u
  scale : Chamber.frequency S z = Chamber.counts 0 u

theorem profile (d : Divides H z) (cl : Moment.Closed H S)
    (ok : ∀ p ∈ S, RimWord.Proper (p ∘ z)) (miss : ∀ p ∈ S, ¬ Chamber.Fill (p ∘ z)) :
    ∃ u, Profile S z u := by
  obtain ⟨u,n,s⟩ := Chamber.rigid d cl ok miss
  exact ⟨u,ok,miss,n,s⟩

def average (f : ℕ → ℤ) :=
  ∑ i : Fin 18, f (Chamber.signatures i) * Chamber.counts 0 1 i

variable {u : ℤ}

theorem Profile.read (c : Profile S z u) (f : ℕ → ℤ) :
    ∑ p ∈ S, f (Six.signature (p ∘ z)) = average f * u := by
  have scale (i : Fin 18) : Chamber.counts 0 u i = Chamber.counts 0 1 i * u := by
    fin_cases i <;> simp [Chamber.counts]
  unfold average
  rw [Finset.sum_mul]
  simp_rw [mul_assoc, ← scale,← c.scale, Chamber.frequency, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  conv_lhs => rw [← mul_one (f _), ← Chamber.entry_sum (c.ok p hp) (c.misses p hp),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold Chamber.entry
  split
  · next e => rw [e]
  simp

def flag (i k : ℕ) : ℤ := if (k / i) % 2 = 1 then 1 else 0
def eqFee (a b : Ink) : ℤ := if a = b then 1 else 0

/-- Each bit of the signature remembers one equality of colours. -/
theorem marks (w : Word 6) :
    let k := Six.signature w
    flag 2 k = eqFee (w 0) (w 2) ∧ flag 4 k = eqFee (w 0) (w 3) ∧
    flag 8 k = eqFee (w 0) (w 4) ∧ flag 64 k = eqFee (w 1) (w 3) ∧
    flag 256 k = eqFee (w 1) (w 5) ∧ flag 1024 k = eqFee (w 2) (w 4) ∧
    flag 8192 k = eqFee (w 3) (w 5) := by
  have bits : ∀ (a b c d e f g h i : Bool),
      let k := a.toNat*2 + b.toNat*4 + c.toNat*8 + d.toNat*64 + e.toNat*128 +
        f.toNat*256 + g.toNat*1024 + h.toNat*2048 + i.toNat*8192
      flag 2 k = a.toNat ∧ flag 4 k = b.toNat ∧ flag 8 k = c.toNat ∧
      flag 64 k = d.toNat ∧ flag 256 k = f.toNat ∧ flag 1024 k = g.toNat ∧
      flag 8192 k = i.toNat := by decide +kernel
  have get (a b : Ink) : ((decide (a = b)).toNat : ℤ) = eqFee a b := by
    by_cases h : a = b <;> simp [h,eqFee]
  have code (a b : Ink) (k : ℕ) :
      (decide (a = b)).toNat*k = if a = b then k else 0 := by
    by_cases h : a = b <;> simp [h]
  have h := bits (decide (w 0 = w 2)) (decide (w 0 = w 3)) (decide (w 0 = w 4))
    (decide (w 1 = w 3)) (decide (w 1 = w 4)) (decide (w 1 = w 5))
    (decide (w 2 = w 4)) (decide (w 2 = w 5)) (decide (w 3 = w 5))
  simp only [get,code] at h
  exact h

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
