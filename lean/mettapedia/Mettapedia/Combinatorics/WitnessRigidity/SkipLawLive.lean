import Mettapedia.Combinatorics.WitnessRigidity.SkipLawZeros

/-!
# Many live edges after paying for all active vertices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
open Finset CrossMass CrossRead
open scoped Classical

variable {I : Type*}

noncomputable section

variable {G : I → I → Prop} {x y : Bits I} {i j : I} {S : Finset I}
variable [Fintype I] {m : Bits I → ℝ}
variable {F : Finset I} {z : Bits I}

def nb (G : I → I → Prop) (i : I) := univ.filter (G i)

def arcs (G : I → I → Prop) := (univ : Finset (I × I)).filter fun e => G e.1 e.2

@[simp] theorem mem_nb : j ∈ nb G i ↔ G i j := by simp [nb]

@[simp] theorem mem_arcs {e : I × I} : e ∈ arcs G ↔ G e.1 e.2 := by simp [arcs]

def Live (G : I → I → Prop) (x : Bits I) (i : I) := x i = false ∧ Clear G x i

def edges (G : I → I → Prop) (x : Bits I) :=
  (arcs G).filter fun e => Live G x e.1 ∧ Live G x e.2

omit [Fintype I] in
theorem live_of_edge (h : G i j) (hs : ∀ i j, G i j → G j i) :
    Live G x i ∧ Live G x j ↔ Clear G x i ∧ Clear G x j := by
  exact ⟨fun h => ⟨h.1.2,h.2.2⟩,fun hc =>
    ⟨⟨hc.2 _ (hs _ _ h),hc.1⟩,⟨hc.1 _ h,hc.2⟩⟩⟩

theorem live_iff_dark (h : G i j) (hs : ∀ i j, G i j → G j i) :
    Live G x i ∧ Live G x j ↔ Dark (nb G i ∪ nb G j) x := by
  rw [live_of_edge h hs]
  simp [Dark,Clear,or_imp,forall_and]

theorem Pins.live (h : Pins G ∅ z m) (hd : ∀ i, (nb G i).card ≤ 100) (he : G i j) :
    512 / 1000 ≤ bulk m (fun x => Live G x i ∧ Live G x j) := by
  have hh : (nb G i ∪ nb G j).card ≤ 200 :=
    (card_union_le _ _).trans (Nat.add_le_add (hd i) (hd j))
  simp_rw [live_iff_dark he h.sym]
  refine le_trans ?_ ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 299/300)
    (by norm_num) hh).trans (h.dark _))
  norm_num

theorem Pins.live_mean (h : Pins G ∅ z m) (hd : ∀ i, (nb G i).card ≤ 100) :
    (arcs G).card * (512 / 1000 : ℝ) ≤ ∑ x, m x * (edges G x).card := by
  have he (x : Bits I) :
      m x * ((edges G x).card : ℝ) =
      ∑ e ∈ arcs G, keep m (fun y => Live G y e.1 ∧ Live G y e.2) x := by
    rw [edges,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases hh : Live G x e.1 ∧ Live G x e.2 <;> simp [keep,hh]
  simp_rw [he]
  rw [sum_comm]
  have hh := sum_le_sum (s := arcs G) (fun _ he => h.live hd (mem_arcs.mp he))
  simpa only [sum_const,nsmul_eq_mul,bulk] using hh

theorem number_arcs (G : I → I → Prop) : (arcs G).card = ∑ i, (nb G i).card := by
  have he : (∑ e : I × I, if G e.1 e.2 then 1 else 0 : ℕ) = (arcs G).card := by
    simp [arcs,sum_boole]
  rw [← he,Fintype.sum_prod_type]
  simp [nb,sum_boole]

theorem arc_limit (hd : ∀ i, (nb G i).card ≤ 100) : (arcs G).card ≤ 100 * Fintype.card I := by
  rw [number_arcs]
  exact (sum_le_sum (s := univ) (fun i _ => hd i)).trans_eq (by simp [mul_comm])

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
