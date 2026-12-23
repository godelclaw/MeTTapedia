import MettapediaFourColor.LocalPortLayout

/-!
# Threading pairs through an arbitrary ring of pentagonal petals

Read a path between two fixed colours. Every other exterior position
has colour a. Between successive occurrences of a, two new petals
have the same list of permitted colours. Keep the second petal clear
of one prescribed colour t. This reserves exactly the freedom needed
to finish at the far end, even if a single petal is left over.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Thread

private theorem two (a b t prev : Ink) (avoid : prev ≠ t) :
    ∃ x y : Ink, x ≠ a ∧ x ≠ b ∧ prev ≠ x ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y ∧ y ≠ t := by
  revert a b t prev
  decide +kernel

/-- A path of n new petals between the preceding colour u and the fixed
following colour v. Index zero of the result records the predecessor. -/
theorem path (n : ℕ) (w : ℕ → Ink) (a t u v : Ink)
    (stripe : ∀ i ≤ n, i % 2 = 0 → w i = a) (start : u ≠ t)
    (even : n % 2 = 0 → t = v) (odd : n % 2 = 1 → t ≠ a ∧ t ≠ w n ∧ t ≠ v) :
    ∃ f : ℕ → Ink, f 0 = u ∧ f n ≠ v ∧
      ∀ i < n, f i ≠ f (i+1) ∧ f (i+1) ≠ a ∧ f (i+1) ≠ w i ∧ f (i+1) ≠ w (i+1) := by
  match n with
  | 0 => exact ⟨fun _ => u,rfl,even rfl ▸ start,fun i h => by omega⟩
  | 1 =>
    obtain ⟨ha,hb,hv⟩ := odd rfl
    refine ⟨fun i => if i = 0 then u else t,rfl,hv,?_⟩
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact ⟨start,ha,by rw [stripe 0 (by decide) rfl]; exact ha,hb⟩
  | n+2 =>
    obtain ⟨x,y,xa,xb,ux,ya,yb,xy,yt⟩ := two a (w 1) t u start
    obtain ⟨f,zero,last,ok⟩ := path n (fun i => w (i+2)) a t y v
      (fun i h p => stripe (i+2) (by omega) (by omega)) yt
      (fun h => even (by omega)) (fun h => odd (by omega))
    let g : ℕ → Ink
      | 0 => u
      | 1 => x
      | i+2 => f i
    refine ⟨g,rfl,last,?_⟩
    intro i hi
    match i with
    | 0 => exact ⟨ux,xa,by rw [stripe 0 (by omega) rfl]; exact xa,xb⟩
    | 1 =>
      change x ≠ f 0 ∧ f 0 ≠ a ∧ f 0 ≠ w 1 ∧ f 0 ≠ w 2
      rw [zero,stripe 2 (by omega) rfl]
      exact ⟨xy,ya,yb,ya⟩
    | i+2 => exact ok i (by omega)

private theorem ends (a b c : Ink) (bc : b ≠ c) :
    ∃ u v t : Ink, u ≠ a ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ u ∧ u ≠ t ∧
      (b = a → t = v) ∧ (b ≠ a → t ≠ a ∧ t ≠ b ∧ t ≠ v) := by
  revert a b c
  decide +kernel

/-- Slot j on the circle precedes petal j. The last petal meets
both the last slot and slot zero. -/
theorem ring (n : ℕ) (w : ℕ → Ink) (a : Ink) (wrap : w (n + 2) = w 0)
    (diff : w (n + 1) ≠ w 0) (style : ∀ i ≤ n + 1, w i = a ↔ i % 2 = 1) :
    ∃ x : ℕ → Ink, x (n + 2) = x 0 ∧
      ∀ i < n + 2, x i ≠ x (i + 1) ∧ x i ≠ a ∧ x i ≠ w i ∧ x i ≠ w (i + 1) := by
  obtain ⟨u,v,t,ua,uc,va,vb,vc,vu,ut,tv,tail⟩ := ends a _ _ diff
  obtain ⟨f,zero,last,ok⟩ := path n (fun i => w (i+1)) a t u v
    (fun i h p => (style _ (by omega)).mpr (by omega)) ut
    (fun h => tv ((style _ (by omega)).mpr (by omega)))
    (fun h => tail (mt (style _ (by omega)).mp (by omega)))
  let x := fun i => if i = n + 1 then v else if i ≤ n then f i else u
  have early (i) (hi : i ≤ n) : x i = f i := by
    simp [x, hi, show i ≠ n + 1 by omega]
  have final : x (n + 1) = v := by simp [x]
  have back : x (n + 2) = u := by simp [x]
  refine ⟨x,by rw [back,early 0 (Nat.zero_le _),zero],?_⟩
  intro i hi
  by_cases e : i = n + 1
  · subst i
    rw [final,back,wrap]
    exact ⟨vu,va,vb,vc⟩
  rw [early i (by omega)]
  have step : f i ≠ x (i+1) := by
    by_cases h : i = n
    · subst i
      rw [final]
      exact last
    rw [early (i+1) (by omega)]
    exact (ok i (by omega)).1
  refine ⟨step,?_⟩
  match i with
  | 0 =>
    rw [zero,(style 1 (by omega)).mpr rfl]
    exact ⟨ua,uc,ua⟩
  | i+1 => exact (ok i (by omega)).2

end Thread
end
end FourColor.Augment.Local.Port.Wheel
