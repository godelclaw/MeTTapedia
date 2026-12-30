import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesSplit

/-!
# Recovering every promised answer from the residual tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {c q l v : ℕ}

variable {W R' T' : Finset (Finset I)}

def trim (G : Finset (Finset I)) (U : Finset I) := G.image (· ∩ U)

theorem trimmed : DNF (trim G U) B ↔ DNF G (B ∩ U) := by
  constructor
  · rintro ⟨E,he,hd⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp he
    refine ⟨_,ha,disjoint_right.mpr ?_⟩
    intro i hi hx
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    exact disjoint_left.mp hd (mem_inter.mpr ⟨hx,hj⟩) hi
  rintro ⟨E,he,hd⟩
  refine ⟨_,mem_image_of_mem _ he,disjoint_left.mpr ?_⟩
  intro i hi hx
  obtain ⟨hi,hj⟩ := mem_inter.mp hi
  exact disjoint_left.mp hd hi (mem_inter.mpr ⟨hx,hj⟩)

theorem Split.agrees (h : Split G (topTests G U b) a b H R' C n)
    (ht : Serves R' C b v (a+c) T') (hu : b+a ≤ U.card)
    (hs : ∀ E ∈ G, E ⊆ U) (hw : ∀ E ∈ G, E.card ≤ a) :
    Agrees G (trim (H ∪ T') U) b := by
  intro B hb
  rw [trimmed]
  constructor
  · rintro ⟨E,he,hd⟩
    obtain ⟨X,hx,hb',hd'⟩ := extend_test hu (hw _ he) hb hd.symm
    exact (h.accept ht (mem_filter.mpr ⟨hx,⟨E,he,hd'.symm⟩⟩)).sub hb'
  intro hd
  obtain ⟨E,he,hx⟩ := h.valid ht ((card_le_card inter_subset_left).trans hb) hd
  exact ⟨_,he,disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp hx hi (mem_inter.mpr ⟨hj,hs _ he hi⟩)⟩

theorem Split.width (h : Split G W a b H R' C n) (ht : Serves R' C b v (a+c) T')
    (hw : ∀ E ∈ G, E.card ≤ a) (he : E ∈ trim (H ∪ T') U) : E.card ≤ a+c := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp he
  apply (card_le_card inter_subset_left).trans
  rcases mem_union.mp hs with hE|hE
  · exact (hw _ (h.frozen hE)).trans (Nat.le_add_right ..)
  exact ht.width _ hE

theorem residual_count (hu : b+a ≤ U.card) (hs : ∀ E ∈ G, E ⊆ U)
    (hw : ∀ E ∈ G, E.card ≤ a) (hb : 0 < b) (ha : 4*(b+1) ≤ b+a)
    (hv : v ≤ a) (hc : b*(v-1) ≤ c) :
    ∃ H, Agrees G H b ∧
      2*scaleCost b a*H.card + v*(b+a).choose b ≤
        scaleCost b a*((b+a+1).choose b+(b+a).choose b) ∧
      ∀ E ∈ H, E.card ≤ a+c := by
  obtain ⟨H,R,C,n,h⟩ := split_exists (W := topTests G U b)
    (fun _ hx => topTests_size hx) hw (fun _ hx => (mem_filter.mp hx).2)
  obtain ⟨T,ht,hl⟩ := iterate h.pairs hb ha hv hc
  refine ⟨_,h.agrees ht hu hs hw,?_,fun _ => h.width ht hw⟩
  have he := h.cost (fun _ hx => topTests_size hx)
  have hh : (trim (H ∪ T) U).card ≤ H.card+T.card := card_image_le.trans (card_union_le ..)
  linarith [Nat.mul_le_mul_left (scaleCost b a) he,
    Nat.mul_le_mul_left (2*scaleCost b a) hh]

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
