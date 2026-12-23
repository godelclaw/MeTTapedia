import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportComparison

/-!
# A uniform witness at least as strong as an arbitrary pair of plans

The two matchings can be required to use only positive entries of the
two original plans, respectively.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]

instance : Finite (Block X Y) :=
  Finite.of_injective (fun B => (B.a,B.b)) (by
    rintro ⟨a,b,ha,h₁,h₂,h₃,h₄⟩ ⟨a',b',ha',h₁',h₂',h₃',h₄'⟩ he
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    rfl)

def excess (c d e : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :=
  value p q c - value p q d - value p q e

def score (c d e : X → Y → ℝ) (B : Block X Y) :=
  value (uniform (rows B.a)) (uniform (cols B.a)) c -
    cost (uniform B.a) d - cost (uniform B.b) e

variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ}

theorem extract_score (hp : Law p) (hq : Law q) (hπ : Joint p q π) (hρ : Joint p q ρ)
    (c d e : X → Y → ℝ) :
    ∃ B : Block X Y, Within B.a π ∧ Within B.b ρ ∧
      value p q c - cost π d - cost ρ e ≤ score c d e B := by
  let _ := Fintype.ofFinite (Block X Y)
  let S := univ.filter (fun B : Block X Y => Within B.a π ∧ Within B.b ρ)
  have hn : (live p).Nonempty := by
    by_contra hb
    have hh := hp.total
    rw [(trivial_of_empty hπ hb).1] at hh
    simp at hh
  obtain ⟨B,h₁,h₂⟩ := inside hπ hρ hn
  obtain ⟨U,hu,hm⟩ := exists_max_image S (score c d e)
    ⟨B,mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩⟩
  have ht : Respond c d e (score c d e U) p q π ρ := by
    apply respond hπ hρ
    intro V hV hV'
    apply V.response
    have hh := hm V (mem_filter.mpr ⟨mem_univ _,hV,hV'⟩)
    unfold score at *
    linarith
  obtain ⟨σ,hσ,hc⟩ := ht
  rw [hp.total] at hc
  refine ⟨U,(mem_filter.mp hu).2.1,(mem_filter.mp hu).2.2,?_⟩
  linarith [value_le hp hq hσ c]

theorem score_le (c d e : X → Y → ℝ) (B : Block X Y) :
    score c d e B ≤ excess c d e (uniform (rows B.a)) (uniform (cols B.a)) := by
  have hr : Law (uniform (rows B.a)) := uniform_law (B.live.image _)
  have hs : Law (uniform (cols B.a)) := uniform_law (B.live.image _)
  exact sub_le_sub (sub_le_sub_left (value_le hr hs B.units.1 d) _) (value_le hr hs B.units.2 e)

theorem support_left {a : Finset (X × Y)} (hπ : Joint p q π) (h : Within a π) :
    rows a ⊆ live p := by
  intro x hx
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨mem_univ _,(h _ hu).trans_le (hπ.le_row _ _)⟩

theorem support_right {a : Finset (X × Y)} (hπ : Joint p q π) (h : Within a π) :
    cols a ⊆ live q := by
  intro y hy
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_univ _,(h _ hu).trans_le (hπ.le_col _ _)⟩

theorem uniform_witness (hp : Law p) (hq : Law q) (c d e : X → Y → ℝ) :
    ∃ s ⊆ live p, ∃ t ⊆ live q, s.Nonempty ∧ s.card = t.card ∧
      excess c d e p q ≤ excess c d e (uniform s) (uniform t) := by
  obtain ⟨π,hπ,h₁⟩ := attained hp hq d
  obtain ⟨ρ,hρ,h₂⟩ := attained hp hq e
  obtain ⟨B,hb,_,hc⟩ := extract_score hp hq hπ hρ c d e
  rw [h₁,h₂] at hc
  exact ⟨_,support_left hπ hb,_,support_right hπ hb,B.live.image _,
    B.left.1.trans B.left.2.symm,hc.trans (score_le c d e B)⟩


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
