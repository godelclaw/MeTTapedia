import Mettapedia.ProbabilityTheory.WitnessWeightsWire

open Mettapedia.ProbabilityTheory.WitnessWeights.WireProfiles

theorem supportCertificate :
  let C := Fin 3
  let D := fun (l r u v : C → ℚ) i =>
    l i * r i * ((u (i+1)*v (i+2) + u (i+2)*v (i+1))/2)
  let R := fun (p : C → ℕ) (f : C → ℚ) =>
    ∀ W : (C → ℕ) → (C → ℚ) → Prop, W 0 1 → (∀ i, W (Pi.single i 1) (Pi.single i 1)) →
      (∀ a b c d l r u v, W a l → W b r → W c u → W d v → W (a+b+c+d) (D l r u v)) →
      W p f
  (∀ p f, R p f → (∀ i, 0 ≤ f i) ∧ ∀ i j, f j ≠ 0 →
    (if ∃ a, f a = 0 then (2 : ℚ) else 1) * f i ≤ 2^(p 0 + p 1 + p 2) * f j) ∧
  ∀ (n : ℕ) (i : C),
    (∃ f, R (Pi.single i n) f ∧ (∀ j, 0 < f j) ∧ ∀ j, j ≠ i → f i = 2^n * f j) ∧
    (∃ f, R ((Pi.single i n : C → ℕ) + Pi.single (i+1) 1) f ∧ f (i+1) = 0 ∧
      0 < f (i+2) ∧ f i = 2^n * f (i+2)) := by
  dsimp only
  constructor
  · intro p f h
    have w : Wire p f := h Wire .free Wire.pin fun _ _ _ _ _ _ _ _ => Wire.node
    exact ⟨Bound.nn w.bound,w.support_ratio⟩
  · intro n i
    have elim {p f} (w : Wire p f) :
        ∀ W : Pins → V → Prop, W 0 1 → (∀ t, W (Pi.single t 1) (Pi.single t 1)) →
          (∀ a b c d l r u v, W a l → W b r → W c u → W d v → W (a+b+c+d) (l*r*Q u v)) →
          W p f := by
      intro W e u m
      induction w with
      | free => exact e
      | pin j => exact u j
      | node _ _ _ _ a b c d => exact m _ _ _ _ _ _ _ _ a b c d
    obtain ⟨⟨x,hx,r⟩,⟨y,hy,t⟩⟩ := support_sharp n i
    exact ⟨⟨x,elim hx,r⟩,⟨y,elim hy,t⟩⟩

theorem colourCertificate :
    let C := Fin 3
    let D := fun (l r u v : C → ℚ) i =>
      l i * r i * ((u (i+1)*v (i+2) + u (i+2)*v (i+1))/2)
    let R := fun (p : C → ℕ) (f : C → ℚ) =>
      ∀ W : (C → ℕ) → (C → ℚ) → Prop, W 0 1 → (∀ i, W (Pi.single i 1) (Pi.single i 1)) →
        (∀ a b c d l r u v, W a l → W b r → W c u → W d v → W (a+b+c+d) (D l r u v)) →
        W p f
    (∀ p f, R p f → (∀ i, 0 ≤ f i) ∧ ∀ i j, f j ≠ 0 →
      2*f i ≤ (2^(p 0 + p 1 + p 2) + 2^(p i))*f j) ∧
    ∀ a b c : ℕ, ∃ f, R ![a+1,b,c] f ∧ (∀ i, 0 < f i) ∧
      f 0 = 2^a * (2^(b+c)+1) * f 1 := by
  dsimp only
  constructor
  · intro p f h
    have w : Wire p f := h Wire .free Wire.pin fun _ _ _ _ _ _ _ _ => Wire.node
    exact ⟨Bound.nn w.bound,w.ratio⟩
  · intro a b c
    refine ⟨attaining a b c,?_,attaining_pos _ _ _,attaining_ratio _ _ _⟩
    intro W e u m
    have gen {p f} (w : Wire p f) : W p f := by
      induction w with
      | free => exact e
      | pin j => exact u j
      | node _ _ _ _ l r x y => exact m _ _ _ _ _ _ _ _ l r x y
    exact gen (attaining_wire a b c)
