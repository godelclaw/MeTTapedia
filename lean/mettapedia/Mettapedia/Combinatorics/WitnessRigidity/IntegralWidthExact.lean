import Mettapedia.Combinatorics.WitnessRigidity.IntegralWidthAdvance

/-!
# Descending fixed-order products from the fraction field

The transfer is for an integral output. Its fractional representation
need not have any integral transition matrices.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
open Finset Matrix PrefixRank Module
open scoped Classical nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

variable {E : Type*} {n w : ℕ}

theorem transport {S T : Type*} [CommRing S] [CommRing T] {f : Word E n → S}
    (h : Realizes f w) (φ : S →+* T) : Realizes (φ ∘ f) w := by
  obtain ⟨M,i,j,ok⟩ := h
  refine ⟨fun k a => (M k a).map φ,i,j,fun x => ?_⟩
  have eq : (run M x).map φ = run (fun i a => (M i a).map φ) x := by
    rw [← RingHom.mapMatrix_apply]
    simp only [run,map_list_prod,List.map_ofFn,Function.comp_def,RingHom.mapMatrix_apply]
  rw [← eq,Matrix.map_apply,Function.comp_apply,ok]

variable [Fintype E] [Nonempty E]

theorem program (j : Fin w) {f : Fin w → Word E (n+1) → R}
    (h : Shared (liftFamily K f) w) :
    ∃ M : Layers E R (n+1) w, ∀ i x, f i x = run M x i j := by
  induction n with
  | zero =>
    refine ⟨fun _ a => Matrix.of fun i _ => f i (fun _ => a), ?_⟩
    intro i x
    have e : (fun _ : Fin 1 => x 0) = x := by funext l; rw [Subsingleton.elim l 0]
    simp [run,e]
  | succ n ih =>
    obtain ⟨A,g,hg,eq⟩ := step K h
    obtain ⟨B,hB⟩ := ih hg
    refine ⟨Fin.cons (α := fun _ => E → Matrix (Fin w) (Fin w) R) A B, ?_⟩
    intro i x
    have first := eq i (x 0) (Fin.tail x)
    rw [PrefixRank.cons, Fin.cons_self_tail] at first
    rw [first]
    simp only [hB,run,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ,Matrix.mul_apply,
      Fin.tail]

theorem integral_iff (len : 0 < n) (pos : 0 < w) (f : Word E n → R) :
    Realizes f w ↔ Bounded (algebraMap R K ∘ f) w := by
  refine ⟨fun h => (transport h _).bounded,fun h => ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    let j : Fin w := ⟨0,pos⟩
    have sh : Shared (liftFamily K (fun _ : Fin w => f)) w := by
      intro m hm
      exact (rank_submatrix_le (cut (algebraMap R K ∘ f) m)
        (Prod.snd (α := Fin w)) id).trans (h m hm)
    obtain ⟨M,ok⟩ := program K j sh
    exact ⟨M,j,j,ok j⟩

theorem descent (len : 0 < n) (pos : 0 < w) (f : Word E n → R) :
    Realizes f w ↔ Realizes (algebraMap R K ∘ f) w := by
  rw [integral_iff K len pos f,realizes_iff len pos]

theorem polynomial (len : 0 < n) (pos : 0 < w) (f : MvPolynomial (Fin n) R) :
    AnyDegree f w ↔ AnyDegree (MvPolynomial.map (algebraMap R K) f) w := by
  obtain ⟨d,h⟩ := inBox_exists f
  rw [any_iff h,any_iff (h.map _),table_map,descent K len pos]

end Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
