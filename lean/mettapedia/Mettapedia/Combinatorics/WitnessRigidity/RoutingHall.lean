import Mathlib.Combinatorics.Hall.Finite
import Mettapedia.Combinatorics.WitnessRigidity.RoutingEstimate

/-!
# Bounded-degree tables with small-set matchings

For any request of at most n distinct groups, the table must allow
distinct slots, one from each requested row. Repetitions within a row
are permitted. Count all tables with a small neighborhood and apply
Hall's theorem to a table outside the union.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Routing

variable {G D L : Type*} [Fintype G] [Fintype D] [Fintype L]
  [DecidableEq G] [DecidableEq D] [DecidableEq L]

def Routes (f : G → D → L) (n : ℕ) : Prop :=
  ∀ s : Finset G, #s ≤ n → ∃ a : s → D, Function.Injective (fun i : s => f i (a i))

def confined (s : Finset G) (u : Finset L) : Finset (G → D → L) :=
  Fintype.piFinset fun i => if i ∈ s then
    Fintype.piFinset (fun _ : D => u) else univ

omit [DecidableEq L] in
theorem confined_card (s : Finset G) (u : Finset L) :
    #(confined s u : Finset (G → D → L)) =
      (#u ^ Fintype.card D)^#s *
        (Fintype.card L ^ Fintype.card D)^(Fintype.card G - #s) := by
  rw [confined,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fun]
  rw [prod_ite,filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff,prod_const,prod_const,
    card_sdiff_of_subset (subset_univ _),card_univ]

def failures (G D L : Type*) [Fintype G] [Fintype D] [Fintype L]
    [DecidableEq G] [DecidableEq D] [DecidableEq L] (t : ℕ) : Finset (G → D → L) :=
  (powersetCard t univ).biUnion fun s =>
    (powersetCard t univ).biUnion fun u => confined s u

theorem failure_bound (t : ℕ) :
    #(failures G D L t) ≤ estimate (Fintype.card G) (Fintype.card L) (Fintype.card D) t := by
  let c := (t ^ Fintype.card D)^t *
    (Fintype.card L ^ Fintype.card D)^(Fintype.card G - t)
  have aux (s : Finset G) (hs : s ∈ powersetCard t univ) :
      #((powersetCard t univ).biUnion fun u : Finset L =>
        (confined s u : Finset (G → D → L))) ≤ (Fintype.card L).choose t * c := by
    refine card_biUnion_le.trans ?_
    have e (u : Finset L) (hu : u ∈ powersetCard t univ) :
        #(confined s u : Finset (G → D → L)) = c := by
      rw [confined_card,(mem_powersetCard.mp hu).2,(mem_powersetCard.mp hs).2]
    rw [sum_congr rfl e,sum_const,card_powersetCard,card_univ,smul_eq_mul]
  unfold failures
  refine card_biUnion_le.trans ((sum_le_sum aux).trans ?_)
  rw [sum_const,card_powersetCard,card_univ,smul_eq_mul]
  exact le_rfl

theorem small_matching {n : ℕ} (size : n ≤ Fintype.card L) (f : G → D → L)
    (ok : ∀ t, 0 < t → t ≤ n → f ∉ failures G D L t) : Routes f n := by
  intro s sn
  let cells (i : s) := univ.image (f i)
  have hall (w : Finset s) : #w ≤ #(w.biUnion cells) := by
    by_contra! h
    have le : #w ≤ n := (card_le_univ w).trans (by simpa using sn)
    obtain ⟨u,sub,univ',hu⟩ := exists_subsuperset_card_eq (subset_univ _) h.le
      (show #w ≤ #(univ : Finset L) by rw [card_univ]; exact le.trans size)
    apply ok #w (Nat.zero_lt_of_lt h) le
    refine mem_biUnion.mpr ⟨w.image Subtype.val,mem_powersetCard.mpr
      ⟨subset_univ _,card_image_of_injective _ Subtype.val_injective⟩,?_⟩
    refine mem_biUnion.mpr ⟨u,mem_powersetCard.mpr ⟨univ',hu⟩,?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    split
    next hi =>
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      apply Fintype.mem_piFinset.mpr
      intro d
      exact sub (mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ (mem_univ d)⟩)
    exact mem_univ _
  obtain ⟨p,inj,hp⟩ := (all_card_le_biUnion_card_iff_existsInjective' cells).mp hall
  choose a _ eq using fun i => mem_image.mp (hp i)
  exact ⟨a,by simpa only [eq] using inj⟩

theorem existence {a n : ℕ} (large : n ≤ Fintype.card G) (size : n ≤ Fintype.card L)
    (nz : 0 < Fintype.card L) (degree : Fintype.card D = a+2)
    (room : 18 * Fintype.card G * Fintype.card L * n^a ≤ (Fintype.card L)^(a+2)) :
    ∃ f : G → D → L, Routes f n := by
  let E := (range n).biUnion fun j => failures G D L (j+1)
  have lt : #E < #(univ : Finset (G → D → L)) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fun,degree]
    refine lt_of_le_of_lt card_biUnion_le (geometric (by positivity) ?_)
    intro t ht
    have g := failure_bound (G := G) (D := D) (L := L) (t+1)
    rw [degree] at g
    exact (Nat.mul_le_mul_left _ g).trans (estimate_bound
      ((Nat.succ_le_of_lt ht).trans large) ht room)
  obtain ⟨f,_,outside⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨f,small_matching size f ?_⟩
  rintro (_|t) ht hn mem
  · omega
  exact outside (mem_biUnion.mpr ⟨t,mem_range.mpr hn,mem⟩)

theorem table (n : ℕ) (hn : 0 < n) :
    ∃ f : Fin (12*n) → Fin 6 → Fin (3*n), Routes f n := by
  apply existence (a := 4) <;> simp only [Fintype.card_fin]
  · omega
  · omega
  · omega
  · ring_nf
    exact Nat.mul_le_mul_left _ (by decide)

end Mettapedia.Combinatorics.WitnessRigidity.Routing
