import Mettapedia.Combinatorics.WitnessRigidity.LocalDistributionExtension

/-!
# Observed extension equations at arbitrary finite depth
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
open Finset SimpleGraph
open scoped Classical

variable {V A : Type*} [DecidableEq V] [Fintype A]
variable {s t : Finset V} {k N : ℕ} {a b : V → A}

noncomputable section

variable [Fintype V] {p : Counts V A} {μ : Weights V A} {i : V}

/-- An outcome records a *coloured* marked pattern. The children of a
deletion equation are indexed by actual colours, even when several
alternatives have the same observation. -/
structure System (Ω A : Type*) where
  empty : Ω
  zero : Ω → Prop
  step : Ω → (A → Ω) → Prop

variable {Ω : Type*} {D : System Ω A} {G : SimpleGraph V}
variable {read : Finset V → (V → A) → Ω} {m : Ω → ℕ}

def Proper (G : SimpleGraph V) (s : Finset V) (a : V → A) :=
  ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → a x ≠ a y

structure Table (D : System Ω A) (m : Ω → ℕ) : Prop where
  positive : 0 < m D.empty
  zero : ∀ o, D.zero o → m o = 0
  extension : ∀ o f, D.step o f → ∑ c, m (f c) = m o

structure Reads (G : SimpleGraph V) (D : System Ω A) (k : ℕ)
    (read : Finset V → (V → A) → Ω) : Prop where
  empty : ∀ a, read ∅ a = D.empty
  local_eq : ∀ s, s.card ≤ k → ∀ a b, Agrees s a b → read s a = read s b
  bad : ∀ s, s.card ≤ k → ∀ a, ¬ Proper G s a → D.zero (read s a)
  step : ∀ s, s.card < k → ∀ i ∉ s, ∀ a,
    D.step (read s a) (fun c => read (insert i s) (Function.update a i c))

omit [Fintype V] in
theorem Reads.rows (h : Reads G D k read) (hm : Table D m) :
    Rows (fun s a => m (read s a)) (m D.empty) k := by
  refine ⟨hm.positive,fun a => congrArg m (h.empty a),?_,?_⟩
  · intro s hs a b he
    exact congrArg m (h.local_eq s hs a b he)
  · intro s hs i hi a
    exact hm.extension _ _ (h.step s hs i hi a)

def Accepts (G : SimpleGraph V) (A : Type*) [Fintype A] (k : ℕ) :=
  ∃ μ : Weights V A, Laws μ k ∧
    ∀ s a, s.card ≤ k → 0 < μ s a → Proper G s a

theorem Reads.accepts (h : Reads G D k read) (hm : Table D m) (d : A) :
    Accepts G A k := by
  refine ⟨_,(h.rows hm).laws d,?_⟩
  intro s a hs ha
  by_contra hn
  exact (supported ha).ne' (hm.zero _ (h.bad s hs a hn))

theorem Accepts.down {l : ℕ} (h : Accepts G A k) (hle : l ≤ k) : Accepts G A l := by
  obtain ⟨μ,hμ,hp⟩ := h
  exact ⟨μ,⟨hμ.nn,fun s hs => hμ.total s (hs.trans hle),
    fun s t hst ht => hμ.restrict s t hst (ht.trans hle)⟩,
    fun s a hs => hp s a (hs.trans hle)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
