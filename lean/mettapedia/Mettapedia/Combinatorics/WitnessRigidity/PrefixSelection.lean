import Mettapedia.Combinatorics.WitnessRigidity.PrefixGuards
import Mettapedia.Combinatorics.WitnessRigidity.IsolationTransfer

/-!
# Exact-one selectors on ordinary satisfiable Boolean formulas
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead ProbeProjection ProbeProjection.Rows LabelCover Isolation SkipProgram SkipLaw SkipHosts SkipTrace
open scoped Classical

noncomputable section

variable {I Q : Type} {L Y K R : Type*}
variable [Fintype I] [Fintype L] [Fintype Y] [Fintype R]

/-- Number of allocated symbols for v source bits, n witness bits,
m label bits and a balanced parity tree of height k. -/
def capacity (v n m k : ℕ) := budget v n (1 + 100 * (label_size m k + 1))

theorem encoding {k b : ℕ} (e : Tag Y ↪ Bits R)
    {T : I → Finset (Alphabet L)} (ht : ∀ i, (T i).card ≤ 100)
    (hk : Fintype.card Y ≤ 2^k)
    (hb : capacity (Fintype.card I) (Fintype.card Y) (Fintype.card L) k ≤ b) :
    Encodes T (dom e b) (sat e b) := by
  intro w d
  obtain ⟨a,ha,hu,ea⟩ := build d (fun i y => label w y ∈ T i)
    (fun i => membership hk w (ht i))
  have hn : a.uses.Nodup := by rw [hu]; exact nodup_toList _
  obtain ⟨p,hp,he⟩ := Form.wire e (ha.trans hb) hn
  refine ⟨p,hp,fun x => ⟨(he x).1,?_⟩⟩
  funext y
  exact propext (((he x).2 y).trans (ea x y))

theorem alphabet_card : Fintype.card (Alphabet L) = 2^Fintype.card L := by
  simp [Alphabet]

variable [Fintype Q] [Fintype K]

theorem lower {k b D : ℕ} {G : I → I → Prop} {side : I → Bool}
    (hs : ∀ i j, G i j → G j i) (hc : Across G side)
    (hd : ∀ i, (nb G i).card ≤ 100) (hg : Hard D G)
    (e : Tag Y ↪ Bits R) (hk : Fintype.card Y ≤ 2^k)
    (hb : capacity (Fintype.card I) (Fintype.card Y) (Fintype.card L) k ≤ b)
    (hq : 2 ≤ 2^Fintype.card L) (hr : 100 * Fintype.card I ≤ 2^Fintype.card L)
    (hsize : Fintype.card K * 2^Fintype.card L * (2^Fintype.card L - 1) < 2^Fintype.card Y)
    (F : K → Finset (Bits Y)) (M : Machine (Address b R) Q) (out : Q → K)
    (h : Solves M out (dom e b) (sat e b) F (Fintype.card I / 10000)) :
    2^(Fintype.card I / D) ≤ Fintype.card Q := by
  rw [← alphabet_card] at hq hr hsize
  obtain ⟨T,ht,he⟩ := graph_table hs hc hd hq hr
  exact selection_lower hg he (encoding e ht hk hb) hq F hsize h

/-- All sufficiently large even source sizes. The filters, control, header
encoding and output map may all be nonuniform and may be chosen together. -/
theorem all_large :
    ∃ D : ℕ, 0 < D ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ n l k b : ℕ, n ≤ 2^k → capacity (m+m) n l k ≤ b →
        2 ≤ 2^l → 100 * (m+m) ≤ 2^l →
      ∀ (R K Q : Type) [Fintype R] [Fintype K] [Fintype Q],
        Fintype.card K * 2^l * (2^l - 1) < 2^n →
      ∀ (e : Tag (Fin n) ↪ Bits R) (F : K → Finset (Bits (Fin n)))
        (M : Machine (Address b R) Q) (out : Q → K),
        Solves M out (dom e b) (sat e b) F ((m+m) / 10000) →
        2^((m+m) / D) ≤ Fintype.card Q := by
  obtain ⟨D,hD,m₀,h₀⟩ := SkipHosts.all_large
  refine ⟨D,hD,m₀,?_⟩
  intro m hm n l k b hk hb hq hr R K Q _ _ _ hsize e F M out h
  obtain ⟨G,hs,hc,hd,hg⟩ := h₀ m hm
  have he : Fintype.card (Vertex (Fin m)) = m+m := by simp [Vertex]
  rw [← he] at hb hr h ⊢
  apply lower (L := Fin l) (k := k) hs hc hd hg e _ _ _ _ _ F M out h <;>
    simp only [Fintype.card_fin] <;> assumption

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
