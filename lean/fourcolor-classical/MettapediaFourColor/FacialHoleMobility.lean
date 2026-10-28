import MettapediaFourColor.FacialComponentBoundary
import FourColor.Color

/-!
# Moving a hole across a facial star

For five cyclic neighbours, one actual Kempe switch can either free a
colour or make a prescribed neighbour's colour unique. For six neighbours
the target is either of two consecutive neighbours. The four remaining
ports give complementary connections which cannot cross in the same
spherical exterior. The selected switch retains its whole component.

These local movements do not assert that a strip repair strategy finishes.
-/

namespace FourColor.FacialHoleMobility

open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

def Cyclic {n : ℕ} [NeZero n] (f : Fin n → Color) : Prop :=
  ∀ i, f i ≠ f (i+1)

def Missing {n : ℕ} (f : Fin n → Color) : Prop :=
  ∃ c, ∀ i, c ≠ f i

def Unique {n : ℕ} (f : Fin n → Color) (j : Fin n) : Prop :=
  ∀ i, f i = f j → i = j

def Exit {n : ℕ} (targets : Finset (Fin n)) (f : Fin n → Color) : Prop :=
  Missing f ∨ ∃ j ∈ targets, Unique f j

instance {n : ℕ} [NeZero n] (f : Fin n → Color) : Decidable (Cyclic f) := by
  unfold Cyclic; infer_instance
instance {n : ℕ} (f : Fin n → Color) : Decidable (Missing f) := by
  unfold Missing; infer_instance
instance {n : ℕ} (f : Fin n → Color) (j : Fin n) : Decidable (Unique f j) := by
  unfold Unique; infer_instance
instance {n : ℕ} (t : Finset (Fin n)) (f : Fin n → Color) : Decidable (Exit t f) := by
  unfold Exit; infer_instance

def switched {n : ℕ} (f : Fin n → Color) (a b : Color)
    (bits : Fin n → Bool) (i : Fin n) : Color :=
  if bits i then Equiv.swap a b (f i) else f i

private def Apart (a b c d : Color) : Prop :=
  ∀ e, (e = a ∨ e = b) → (e = c ∨ e = d) → False

private instance (a b c d : Color) : Decidable (Apart a b c d) := by
  unfold Apart; infer_instance

/-- A small colour law; the exterior component choices are not enumerated. -/
private theorem five_apart : ∀ f : Fin 5 → Color,
    Cyclic f → ¬ Exit {0} f → Apart (f 1) (f 3) (f 2) (f 4) := by
  decide +kernel

private theorem six_apart : ∀ f : Fin 6 → Color,
    Cyclic f → ¬ Exit {0,1} f → Apart (f 2) (f 4) (f 3) (f 5) := by
  decide +kernel

private def palette (a b c d : Color) : Color → Color
  | .c0 => a | .c1 => b | .c2 => c | .c3 => d

private theorem five_palette : ∀ f : Fin 5 → Color,
    Cyclic f → ¬ Exit {0} f → Function.Injective (palette (f 1) (f 2) (f 3) (f 4)) := by
  decide +kernel

private theorem six_palette : ∀ f : Fin 6 → Color,
    Cyclic f → ¬ Exit {0,1} f → Function.Injective (palette (f 2) (f 3) (f 4) (f 5)) := by
  decide +kernel

private theorem cyclic_rename {n : ℕ} [NeZero n] (e : Color ≃ Color) (f : Fin n → Color) :
    Cyclic (fun i => e (f i)) ↔ Cyclic f := by
  simp only [Cyclic,e.injective.ne_iff]

private theorem exit_rename {n : ℕ} (e : Color ≃ Color) (t : Finset (Fin n))
    (f : Fin n → Color) : Exit t (fun i => e (f i)) ↔ Exit t f := by
  constructor
  · rintro (⟨c,missing⟩ | ⟨j,mem,unique⟩)
    · exact Or.inl ⟨e.symm c,fun i equal =>
        missing i ((e.apply_symm_apply c).symm.trans (congrArg e equal))⟩
    · exact Or.inr ⟨j,mem,fun i equal => unique i (congrArg e equal)⟩
  · rintro (⟨c,missing⟩ | ⟨j,mem,unique⟩)
    · exact Or.inl ⟨e c,fun i equal => missing i (e.injective equal)⟩
    · exact Or.inr ⟨j,mem,fun i equal => unique i (e.injective equal)⟩

private theorem switched_rename {n : ℕ} (e : Color ≃ Color) (f : Fin n → Color)
    (a b : Color) (bits : Fin n → Bool) :
    switched (fun i => e (f i)) (e a) (e b) bits =
      fun i => e (switched f a b bits i) := by
  funext i
  by_cases hit : bits i = true
  · simp only [switched,hit,↓reduceIte]
    have h := congrArg (fun p : Color ≃ Color => p (e (f i)))
      (Equiv.symm_trans_swap_trans a b e)
    simpa only [Equiv.trans_apply,e.symm_apply_apply] using h.symm
  · simp only [switched,hit,Bool.false_eq_true,↓reduceIte]

private def Responds {n : ℕ} [NeZero n] (targets : Finset (Fin n))
    (f : Fin n → Color) (u v : Fin n) : Prop :=
  ∀ bits : Fin n → Bool, Cyclic f → ¬ Exit targets f →
    Cyclic (switched f (f u) (f v) bits) → bits u = true → bits v = false →
      Exit targets (switched f (f u) (f v) bits)

private instance {n : ℕ} [NeZero n] (t : Finset (Fin n)) (f : Fin n → Color)
    (u v : Fin n) : Decidable (Responds t f u v) := by
  unfold Responds; infer_instance

private theorem responds_rename {n : ℕ} [NeZero n] (e : Color ≃ Color)
    (f : Fin n → Color) (t : Finset (Fin n)) (u v : Fin n)
    (response : Responds t f u v) : Responds t (fun i => e (f i)) u v := by
  intro bits proper bad after start separate
  have old : Cyclic f := (cyclic_rename e f).mp proper
  have notexit : ¬ Exit t f := fun h => bad ((exit_rename e t f).mpr h)
  rw [switched_rename] at after ⊢
  apply (exit_rename e t _).mpr
  exact response bits old notexit ((cyclic_rename e _).mp after) start separate

private def normal5 (a : Color) : Fin 5 → Color := ![a,c0,c1,c2,c3]
private def normal6 (a b : Color) : Fin 6 → Color := ![a,b,c0,c1,c2,c3]

set_option synthInstance.maxSize 2048 in
private theorem five_normal : ∀ a,
    Responds {0} (normal5 a) 1 3 ∧ Responds {0} (normal5 a) 2 4 := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
private theorem six_normal : ∀ a b,
    Responds {0,1} (normal6 a b) 2 4 ∧ Responds {0,1} (normal6 a b) 3 5 := by
  decide +kernel

private theorem five_response : ∀ (f : Fin 5 → Color) (bits : Fin 5 → Bool),
    Cyclic f → ¬ Exit {0} f →
    (Cyclic (switched f (f 1) (f 3) bits) → bits 1 = true → bits 3 = false →
      Exit {0} (switched f (f 1) (f 3) bits)) ∧
    (Cyclic (switched f (f 2) (f 4) bits) → bits 2 = true → bits 4 = false →
      Exit {0} (switched f (f 2) (f 4) bits)) := by
  intro f bits proper bad
  let e : Color ≃ Color := Equiv.ofBijective (palette (f 1) (f 2) (f 3) (f 4))
    (Finite.injective_iff_bijective.mp (five_palette f proper bad))
  let g := normal5 (e.symm (f 0))
  have shape : (fun i => e (g i)) = f := by
    funext i
    fin_cases i <;> simp [e,g,normal5,palette,Equiv.ofBijective_apply]
  obtain ⟨first,second⟩ := five_normal (e.symm (f 0))
  have one := responds_rename e g {0} 1 3 first
  have two := responds_rename e g {0} 2 4 second
  rw [shape] at one two
  exact ⟨one bits proper bad,two bits proper bad⟩

private theorem six_response : ∀ (f : Fin 6 → Color) (bits : Fin 6 → Bool),
    Cyclic f → ¬ Exit {0,1} f →
    (Cyclic (switched f (f 2) (f 4) bits) → bits 2 = true → bits 4 = false →
      Exit {0,1} (switched f (f 2) (f 4) bits)) ∧
    (Cyclic (switched f (f 3) (f 5) bits) → bits 3 = true → bits 5 = false →
      Exit {0,1} (switched f (f 3) (f 5) bits)) := by
  intro f bits proper bad
  let e : Color ≃ Color := Equiv.ofBijective (palette (f 2) (f 3) (f 4) (f 5))
    (Finite.injective_iff_bijective.mp (six_palette f proper bad))
  let g := normal6 (e.symm (f 0)) (e.symm (f 1))
  have shape : (fun i => e (g i)) = f := by
    funext i
    fin_cases i <;> simp [e,g,normal6,palette,Equiv.ofBijective_apply]
  obtain ⟨first,second⟩ := six_normal (e.symm (f 0)) (e.symm (f 1))
  have one := responds_rename e g {0,1} 2 4 first
  have two := responds_rename e g {0,1} 3 5 second
  rw [shape] at one two
  exact ⟨one bits proper bad,two bits proper bad⟩

variable {V : Type} {W : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}

noncomputable section

private theorem select {n : ℕ} [NeZero n] {data : Data G}
    (s : FacialComponentBoundary.Collar H data n)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (ring : ∀ i : Fin n, H.Adj (s.port i) (s.port (i+1)))
    (targets : Finset (Fin n)) (u x v y : Fin n)
    (ux : u < x) (xv : x < v) (vy : v < y)
    (apart : ∀ f, Cyclic f → ¬ Exit targets f → Apart (f u) (f v) (f x) (f y))
    (response : ∀ f bits, Cyclic f → ¬ Exit targets f →
      (Cyclic (switched f (f u) (f v) bits) → bits u = true → bits v = false →
        Exit targets (switched f (f u) (f v) bits)) ∧
      (Cyclic (switched f (f x) (f y) bits) → bits x = true → bits y = false →
        Exit targets (switched f (f x) (f y) bits)))
    (C : H.Coloring Color) :
    ∃ D : H.Coloring Color, ∃ h : History C D,
      h.length ≤ 1 ∧ Exit targets (fun i => D (s.port i)) := by
  classical
  let f : Fin n → Color := fun i => C (s.port i)
  have proper : Cyclic f := fun i => C.valid (ring i)
  by_cases done : Exit targets f
  · exact ⟨C,.refl _,Nat.zero_le _,done⟩
  have activeU : C (s.port u) = f u ∨ C (s.port u) = f v := Or.inl rfl
  have activeX : C (s.port x) = f x ∨ C (s.port x) = f y := Or.inl rfl
  let K := (C.bicoloredSubgraph (f u) (f v)).connectedComponentMk ⟨s.port u,activeU⟩
  let L := (C.bicoloredSubgraph (f x) (f y)).connectedComponentMk ⟨s.port x,activeX⟩
  have alternative := s.connection_alternative cyclic connected planar C
    (f u) (f v) (f x) (f y) (apart f proper done) u x v y ux xv vy activeU activeX
  have finish (a b : Color) (K : (C.bicoloredSubgraph a b).ConnectedComponent)
      (i j : Fin n) (start : s.port i ∈ C.kempeComponentSet a b K)
      (separate : s.port j ∉ C.kempeComponentSet a b K)
      (law : ∀ bits, Cyclic (switched f a b bits) → bits i = true → bits j = false →
        Exit targets (switched f a b bits)) :
      ∃ D : H.Coloring Color, ∃ h : History C D,
        h.length ≤ 1 ∧ Exit targets (fun k => D (s.port k)) := by
    let D := C.swapOnKempeComponent a b K
    let bits : Fin n → Bool := fun k => decide (s.port k ∈ C.kempeComponentSet a b K)
    have reading : (fun k => D (s.port k)) = switched f a b bits := by
      funext k
      by_cases hit : s.port k ∈ C.kempeComponentSet a b K
      · simp [D,bits,switched,hit,C.swapOnKempeComponent_apply_of_mem hit,f]
      · simp [D,bits,switched,hit,C.swapOnKempeComponent_apply_of_not_mem hit,f]
    refine ⟨D,.cons (.switch C a b K) (.refl _),Nat.le_refl _,?_⟩
    rw [reading]
    apply law bits
    · rw [← reading]
      exact fun k => D.valid (ring k)
    · simp [bits,start]
    · simp [bits,separate]
  rcases alternative with left | right
  · exact finish (f u) (f v) K u v (C.mem_kempeComponentSet_self activeU) left
      (fun bits => (response f bits proper done).1)
  · exact finish (f x) (f y) L x y (C.mem_kempeComponentSet_self activeX) right
      (fun bits => (response f bits proper done).2)

/-- One specified neighbour of a five-hole receives a unique colour,
or the hole already has a free colour. The history uses at most one switch. -/
theorem five {data : Data G} (s : FacialComponentBoundary.Collar H data 5)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (ring : ∀ i : Fin 5, H.Adj (s.port i) (s.port (i+1)))
    (C : H.Coloring Color) :
    ∃ D : H.Coloring Color, ∃ h : History C D,
      h.length ≤ 1 ∧ Exit {0} (fun i => D (s.port i)) :=
  select s cyclic connected planar ring {0} 1 2 3 4
    (by decide) (by decide) (by decide) five_apart five_response C

/-- At a six-hole either of two consecutive neighbours can receive the
hole, after at most one switch. Neither individual target is promised. -/
theorem six {data : Data G} (s : FacialComponentBoundary.Collar H data 6)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (ring : ∀ i : Fin 6, H.Adj (s.port i) (s.port (i+1)))
    (C : H.Coloring Color) :
    ∃ D : H.Coloring Color, ∃ h : History C D,
      h.length ≤ 1 ∧ Exit {0,1} (fun i => D (s.port i)) :=
  select s cyclic connected planar ring {0,1} 2 3 4 5
    (by decide) (by decide) (by decide) six_apart six_response C

end
end FourColor.FacialHoleMobility
